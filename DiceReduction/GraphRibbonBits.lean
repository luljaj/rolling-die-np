import DiceReduction.GraphBitEncoding
import DiceReduction.SymbolicTableMachine
import DiceReduction.PlesnikSurfaceRead

namespace DiceReduction.GraphBit.Ribbon
open Graph Graph.Rotation Encoding Symbolic

/-- Number a dart by the row which contains it. Equal keys at different
occurrences are ruled out by distinctness of the physical darts. -/
def dictionary (rows : Fin n → List D) (key : D → Nat) : List Entry :=
  (List.finRange n).flatMap fun i => (rows i).map fun d => (key d,i.val)

private theorem valuesAt_absent (ds : List Entry) (q : Nat) (absent : q ∉ ds.map Prod.fst) :
    valuesAt q ds=[] := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at absent
    simpa [valuesAt,Ne.symm absent.1] using ih absent.2

private theorem valuesAt_member (ds : List Entry) (nd : (ds.map Prod.fst).Nodup)
    (hit : (q,v) ∈ ds) : valuesAt q ds=unary v := by
  induction ds with
  | nil => contradiction
  | cons kv ds ih =>
    rcases List.nodup_cons.mp nd with ⟨fresh,rest⟩
    rcases List.mem_cons.mp hit with eq | hit
    · subst kv
      have tail := valuesAt_absent ds q fresh
      change (if q=q then unary v else []) ++ valuesAt q ds = _
      simp [tail]
    · have diff : kv.1 ≠ q := fun eq => fresh (eq ▸ List.mem_map_of_mem (f:=Prod.fst) hit)
      change (if kv.1=q then unary kv.2 else []) ++ valuesAt q ds = _
      simp [diff,ih rest hit]

theorem lookup_dart (rows : Fin n → List D) (key : D → Nat)
    (distinct : ((List.finRange n).flatMap rows).Nodup)
    (inj : ∀ a b, key a=key b → a=b) (v : Fin n) (d : D) (hd : d ∈ rows v) :
    valuesAt (key d) (dictionary rows key) = unary v.val := by
  apply valuesAt_member
  · have h : (((List.finRange n).flatMap rows).map key).Nodup :=
      distinct.map key (fun i j ne eq => ne (inj i j eq))
    simpa [dictionary,List.map_flatMap,List.map_map,Function.comp_def] using h
  · exact List.mem_flatMap.mpr ⟨v, fin_present v, List.mem_map.mpr ⟨d,hd,rfl⟩⟩

/-- Write one fan of the adjacency record using vertex references. -/
def fan (ref : D → Nat) : List D → List Piece
  | [a] => [.neighbor (ref a), .bit false]
  | [a,b] => [.neighbor (ref a), .bit true, .neighbor (ref b)]
  | _ => []

/-- For a cubic row with both polarities, start at the outgoing dart immediately
after an incoming dart. The outgoing and incoming fans then occur in order. -/
def fans (outgoing : D → Bool) (ref : D → Nat) : List D → List Piece
  | [a,b,c] =>
    let order := if outgoing a && !outgoing c then [a,b,c] else
      if outgoing b && !outgoing a then [b,c,a] else [c,a,b]
    fan ref (order.filter outgoing) ++ fan ref (order.filter fun d => !outgoing d)
  | _ => []

def pieces (rows : Fin n → List D) (outgoing : D → Bool) (ref : D → Nat) : List Piece :=
  (unary n).map Piece.bit ++ (List.finRange n).flatMap fun v => fans outgoing ref (rows v)

private theorem rotations {pre post : List D} {a b c : D} (h : post ++ pre = [a,b,c]) :
    pre ++ post = [a,b,c] ∨ pre ++ post = [b,c,a] ∨ pre ++ post = [c,a,b] := by
  cases post with
  | nil => simp_all
  | cons x xs =>
    cases xs with
    | nil => simp_all
    | cons y ys =>
      cases ys with
      | nil => simp_all
      | cons z zs => cases zs <;> simp_all

private theorem one_in {out : D → Bool} (ref : D → Nat) (a b c : D)
    (ha : out a=false) (hb : out b=true) (hc : out c=true)
    (rot : ∃ pre post, row=pre++post ∧ [a,b,c]=post++pre) :
    fans out ref row=fan ref [b,c] ++ fan ref [a] := by
  obtain ⟨pre,post,rfl,eq⟩ := rot
  rcases rotations eq.symm with h|h|h <;> simp [h,fans,ha,hb,hc]

private theorem one_out {out : D → Bool} (ref : D → Nat) (a b c : D)
    (ha : out a=false) (hb : out b=false) (hc : out c=true)
    (rot : ∃ pre post, row=pre++post ∧ [a,b,c]=post++pre) :
    fans out ref row=fan ref [c] ++ fan ref [a,b] := by
  obtain ⟨pre,post,rfl,eq⟩ := rot
  rcases rotations eq.symm with h|h|h <;> simp [h,fans,ha,hb,hc]

private theorem fan_words (rows : Fin n→List D) (key : D→Nat) (mate : D→D)
    (distinct : ((List.finRange n).flatMap rows).Nodup) (inj : ∀ a b, key a=key b → a=b)
    (p : Ports (Fin n)) (read : Fin n → D) (atMate : ∀ v ∈ p.list, mate (read v) ∈ rows v) :
    (fan (key ∘ mate) (p.list.map read)).flatMap (renderPiece (dictionary rows key)) = encodePorts p := by
  obtain ⟨a,b,ne⟩ := p
  cases b with
  | none =>
    have h := lookup_dart rows key distinct inj a _ (atMate a (by simp [Ports.list]))
    simp [Ports.list,fan,renderPiece,encodePorts,h]
  | some b =>
    have h := lookup_dart rows key distinct inj a _ (atMate a (by simp [Ports.list]))
    have g := lookup_dart rows key distinct inj b _ (atMate b (by simp [Ports.list]))
    simp [Ports.list,fan,renderPiece,encodePorts,h,g,List.append_assoc]

/-- Reading the physical cyclic order suffices to emit both ordered neighbor
fans. The two fan sizes determine the unique cyclic change of polarity. -/
theorem decode_row (I : Incidence n) (rows : Fin n → List D) (v : Fin n)
    (out : D → Bool) (key : D → Nat) (mate : D → D) (inc dep : Fin n → D)
    (distinct : ((List.finRange n).flatMap rows).Nodup)
    (inj : ∀ a b, key a=key b → a=b) (sz : (rows v).length=3)
    (cyclic : ∃ pre post, rows v=pre++post ∧
      (I.incoming v).list.map inc ++ (I.outgoing v).list.map dep=post++pre)
    (neg : ∀ u ∈ (I.incoming v).list, out (inc u)=false)
    (pos : ∀ u ∈ (I.outgoing v).list, out (dep u)=true)
    (atI : ∀ u ∈ (I.incoming v).list, mate (inc u) ∈ rows u)
    (atO : ∀ u ∈ (I.outgoing v).list, mate (dep u) ∈ rows u) :
    (fans out (key ∘ mate) (rows v)).flatMap (renderPiece (dictionary rows key)) =
      encodePorts (I.outgoing v) ++ encodePorts (I.incoming v) := by
  have split : fans out (key ∘ mate) (rows v) =
      fan (key ∘ mate) ((I.outgoing v).list.map dep) ++ fan (key ∘ mate) ((I.incoming v).list.map inc) := by
    generalize (I.incoming v) = pi at cyclic neg ⊢
    generalize (I.outgoing v) = po at cyclic pos ⊢
    obtain ⟨a,optA,_⟩ := pi
    obtain ⟨b,optB,_⟩ := po
    obtain ⟨before,after,he,hs⟩ := cyclic
    have length := congrArg List.length hs
    rw [he,List.length_append] at sz
    cases optA <;> cases optB
    all_goals simp [Ports.list] at length hs neg pos ⊢
    · omega
    · exact one_in _ _ _ _ neg pos.1 pos.2 ⟨_,_,he,hs⟩
    · exact one_out _ _ _ _ neg.1 neg.2 pos ⟨_,_,he,hs⟩
    · omega
  rw [split,List.flatMap_append,fan_words rows key mate distinct inj _ _ atO,
    fan_words rows key mate distinct inj _ _ atI]

theorem resolve_tables (T : AdjacencyTables n) (rows : Fin n→List D)
    (out : D→Bool) (key : D→Nat) (mate : D→D)
    (read : SourceDart (Fin n) → D)
    (distinct : ((List.finRange n).flatMap rows).Nodup) (inj : ∀ a b, key a=key b → a=b)
    (size : ∀ v,(rows v).length=3)
    (cyclic : ∀ v, ∃ pre post, rows v=pre++post ∧ (sourceRing T.incidence v).map read=post++pre)
    (neg : ∀ v u, u ∈ (T.incidence.incoming v).list → out (read (.incoming u v))=false)
    (pos : ∀ v u, u ∈ (T.incidence.outgoing v).list → out (read (.outgoing v u))=true)
    (atI : ∀ v u, u ∈ (T.incidence.incoming v).list → mate (read (.incoming u v)) ∈ rows u)
    (atO : ∀ v u, u ∈ (T.incidence.outgoing v).list → mate (read (.outgoing v u)) ∈ rows u) :
    resolve (pack (dictionary rows key) (pieces rows out (key ∘ mate))) = encodeTables T := by
  rw [resolve_pack,pieces,List.flatMap_append,List.flatMap_map,List.flatMap_assoc]
  have units (bs : Bits) : bs.flatMap (fun b => renderPiece (dictionary rows key) (.bit b)) = bs := by
    induction bs <;> simp_all [renderPiece]
  rw [units]
  unfold encodeTables
  congr 1
  apply congrArg List.flatten
  apply List.map_congr_left
  intro v _
  apply decode_row T.incidence rows v out key mate
    (fun u => read (.incoming u v)) (fun u => read (.outgoing v u)) distinct inj (size v)
    _ (neg v) (pos v) (atI v) (atO v)
  simpa only [sourceRing,List.map_append,List.map_map,Function.comp_def] using cyclic v

end DiceReduction.GraphBit.Ribbon
