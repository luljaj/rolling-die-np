import DiceReduction.PlaneCaps

namespace DiceReduction.Plane

/-- Each boundary dart x is a directed step in the dual from its incident
face to the face across its mate. A vertex disk is one closed dual walk. -/
inductive DualWalk {A B : Type} (m : A → A) (face : A → B) : B → List A → B → Prop where
  | empty (v) : DualWalk m face v [] v
  | step (x) : DualWalk m face (face (m x)) xs t → DualWalk m face (face x) (x::xs) t

def DualCycle {A B : Type} (m : A → A) (face : A → B) (xs : List A) : Prop :=
  ∃ t, DualWalk m face t xs t

theorem DualWalk.append {A B m face s xs t ys u}
    (a : @DualWalk A B m face s xs t) (b : DualWalk m face t ys u) :
    DualWalk m face s (xs++ys) u := by
  induction a with | empty => exact b | step x _ ih => exact .step x (ih b)

theorem DualWalk.cut {A B m face s xs ys t}
    (h : @DualWalk A B m face s (xs++ys) t) :
    ∃ mid, DualWalk m face s xs mid ∧ DualWalk m face mid ys t := by
  induction xs generalizing s with
  | nil => exact ⟨_,.empty _,h⟩
  | cons x xs ih =>
    cases h with
    | step _ w =>
      obtain ⟨mid,a,b⟩ := ih w
      exact ⟨mid,.step _ a,b⟩

theorem DualWalk.head_eq {A B m face s x xs t} (h : @DualWalk A B m face s (x::xs) t) :
    s = face x := by cases h; rfl

theorem DualWalk.tail {A B m face s x xs t} (h : @DualWalk A B m face s (x::xs) t) :
    DualWalk m face (face (m x)) xs t := by cases h; assumption

theorem dual_rotate {A B m face xs ys} (h : @DualCycle A B m face (xs++ys)) :
    DualCycle m face (ys++xs) := by
  obtain ⟨s,w⟩ := h
  obtain ⟨mid,a,b⟩ := w.cut
  exact ⟨mid,b.append a⟩

theorem remove_dart {A B m face p x s}
    (h : @DualCycle A B m face (p++x::s)) :
    DualWalk m face (face (m x)) (s++p) (face x) := by
  obtain ⟨t,w⟩ := dual_rotate h
  have e := w.head_eq
  exact e ▸ w.tail

theorem dual_splice {A B m face p u s left right}
    (inv : m (m u) = u)
    (old : @DualCycle A B m face (p++u::s))
    (newDisk : DualCycle m face (left++m u::right)) :
    DualCycle m face (p ++ (right++left) ++ s) := by
  obtain ⟨t,w⟩ := old
  obtain ⟨mid,a,b⟩ := w.cut
  have next := remove_dart newDisk
  rw [inv] at next
  rw [b.head_eq] at a
  exact ⟨t,(a.append next).append b.tail⟩

/-- Reachability in a dual multigraph from listed seeds by the directed
darts that are still available. Every undirected edge has both darts. -/
inductive DualReach {A B : Type} (m : A → A) (face : A → B) (seeds : List B) (darts : List A) :
    B → Prop where
  | seed : v ∈ seeds → DualReach m face seeds darts v
  | move (d) : d ∈ darts → DualReach m face seeds darts (face d) →
      DualReach m face seeds darts (face (m d))

private theorem list_bound {A} [DecidableEq A] {xs ys : List A} (nd : xs.Nodup)
    (inc : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have ha := inc a (by simp)
    have hh := List.nodup_cons.mp nd
    have sub : ∀ b ∈ xs, b ∈ ys.erase a := by
      intro b hb
      have neq : b ≠ a := fun he => hh.1 (he ▸ hb)
      exact (List.mem_erase_of_ne neq).mpr (inc b (by simp [hb]))
    have le := ih hh.2 sub
    rw [List.length_erase_of_mem ha] at le
    have pos := List.length_pos_of_mem ha
    simp; omega

private theorem cut_edge {A B m face seeds darts v}
    (h : @DualReach A B m face seeds darts v) (newFace : v ∉ seeds) :
    ∃ x ∈ darts, face x ∈ seeds ∧ face (m x) ∉ seeds := by
  induction h with
  | seed listed => exact False.elim (newFace listed)
  | move x present _ ih =>
    by_cases known : face x ∈ seeds
    · exact ⟨x,present,known,newFace⟩
    · exact ih known

/-- Elementary connected-graph bound, counting the actual paired darts.
Each fresh face reached consumes two distinct darts from the remaining
list. No Euler characteristic or graph library is used. -/
theorem dual_size_bound {A B} [DecidableEq A] [DecidableEq B]
    {m : A → A} {face : A → B} (faces : List B) (nd : faces.Nodup)
    (seeds : List B) (darts : List A) (nod : darts.Nodup)
    (paired : ∀ x ∈ darts, m x ∈ darts) (inv : ∀ x ∈ darts, m (m x) = x)
    (cover : ∀ v ∈ faces, DualReach m face seeds darts v) :
    2*faces.length ≤ 2*seeds.length + darts.length := by
  by_cases done : ∀ v ∈ faces, v ∈ seeds
  · have le := list_bound nd done; omega
  · have bad : ∃ v ∈ faces, v ∉ seeds := by
      apply Classical.byContradiction
      intro h; apply done; intro v hv
      exact Classical.byContradiction (fun hn => h ⟨v,hv,hn⟩)
    obtain ⟨v,hv,fresh⟩ := bad
    obtain ⟨x,hx,old,newFace⟩ := cut_edge (cover v hv) fresh
    have neq : m x ≠ x := fun e => newFace (by simpa only [e] using old)
    have mateMem := paired x hx
    have hm := (List.mem_erase_of_ne neq).mpr mateMem
    let rest := (darts.erase x).erase (m x)
    have chars (d : A) : d ∈ rest ↔ d ≠ m x ∧ d ≠ x ∧ d ∈ darts := by
      simp only [rest,(nod.erase x).mem_erase_iff,nod.mem_erase_iff]
    have closed (d : A) (hd : d ∈ rest) : m d ∈ rest := by
      obtain ⟨ne₁,ne₂,active⟩ := (chars d).mp hd
      apply (chars _).mpr
      refine ⟨?_,?_,paired d active⟩
      · intro he; exact ne₂ ((inv d active).symm.trans ((congrArg m he).trans (inv x hx)))
      · intro he; exact ne₁ ((inv d active).symm.trans (congrArg m he))
    have lift {y} (reach : DualReach m face seeds darts y) :
        DualReach m face (face (m x)::seeds) rest y := by
      induction reach with
      | seed h => exact .seed (List.mem_cons_of_mem _ h)
      | move d hd _ ih =>
        by_cases same : d=x
        · subst d; exact .seed (by simp)
        · by_cases rev : d=m x
          · subst d; rw [inv x hx]; exact .seed (List.mem_cons_of_mem _ old)
          · exact .move d ((chars d).mpr ⟨rev,same,hd⟩) ih
    have size : rest.length + 2 = darts.length := by
      have p := List.length_pos_of_mem hm
      have q := List.length_pos_of_mem hx
      rw [List.length_erase_of_mem hx] at p
      simp only [rest,List.length_erase_of_mem hm,List.length_erase_of_mem hx]; omega
    have decrease : rest.length < darts.length := by omega
    have estimate := dual_size_bound faces nd (face (m x)::seeds) rest
      ((nod.erase x).erase (m x)) closed (fun d hd => inv _ ((chars d).mp hd).2.2)
      (fun w hw => lift (cover w hw))
    simp at estimate; omega
termination_by darts.length

theorem dual_visits {A B m face s xs t} (w : @DualWalk A B m face s xs t)
    {seeds darts} (beginning : DualReach m face seeds darts s) (available : ∀ x ∈ xs, x ∈ darts) :
    DualReach m face seeds darts t ∧ ∀ x ∈ xs, DualReach m face seeds darts (face x) := by
  induction w with
  | empty => exact ⟨beginning,by simp⟩
  | step d _ ih =>
    have tail := ih (.move d (available _ (by simp)) beginning)
      (fun x hx => available _ (by simp [hx]))
    exact ⟨tail.1,fun x hx => (List.mem_cons.mp hx).elim (fun he => he ▸ beginning) (tail.2 x)⟩

private theorem split_first {A} {a : A} {xs ys} (h : (a::xs).Sublist ys) :
    ∃ pre rest, ys = pre ++ a::rest ∧ xs.Sublist rest := by
  induction ys with
  | nil => simp at h
  | cons y ys ih =>
    rcases List.sublist_cons_iff.mp h with skip|⟨tail,he,sub⟩
    · obtain ⟨pre,rest,eqv,good⟩ := ih skip
      exact ⟨y::pre,rest,by simp [eqv],good⟩
    · cases he; exact ⟨[],ys,rfl,sub⟩

def alternatingWord {A} (m : A → A) (a b : A) (p q r s : List A) : List A :=
  a :: (p ++ b :: (q ++ m a :: (r ++ m b :: s)))

private theorem crossing_dual_bound {A B} [DecidableEq A] [DecidableEq B]
    (m : A → A) (face : A → B) (a b : A) (p q r s : List A)
    (word := alternatingWord m a b p q r s)
    (shape : word = alternatingWord m a b p q r s := by rfl)
    (cycle : DualCycle m face word) (nd : word.Nodup)
    (closed : ∀ x ∈ word, m x ∈ word) (inv : ∀ x ∈ word, m (m x) = x)
    (faces : List B) (unique : faces.Nodup)
    (seen : ∀ v ∈ faces, ∃ x ∈ word, face x = v) :
    2*faces.length + 2 ≤ word.length := by
  subst word
  let full := alternatingWord m a b p q r s
  let rest := p++q++r++s
  have shuffle : full.Perm (a::b::m a::m b::rest) := by
    apply List.perm_iff_count.mpr
    intro x
    simp [full,alternatingWord,rest,List.count_cons]; omega
  have hn := shuffle.nodup nd
  simp only [List.nodup_cons] at hn
  have ha : a ∈ full := by simp [full,alternatingWord]
  have hb : b ∈ full := by simp [full,alternatingWord]
  have mia := inv _ ha
  have mib := inv _ hb
  have incl (x) (hx : x ∈ rest) : x ∈ full :=
    shuffle.mem_iff.mpr (by simp [hx])
  have none (x) (hx : x ∈ rest) : x ≠ a ∧ x ≠ b ∧ x ≠ m a ∧ x ≠ m b := by
    refine ⟨?_,?_,?_,?_⟩ <;> intro he <;> subst x
    · exact hn.1 (by simp [hx])
    · exact hn.2.1 (by simp [hx])
    · exact hn.2.2.1 (by simp [hx])
    · exact hn.2.2.2.1 hx
  have paired (x) (hx : x ∈ rest) : m x ∈ rest := by
    have known := shuffle.mem_iff.mp (closed _ (incl x hx))
    have back := inv _ (incl x hx)
    have ne := none x hx
    simp only [List.mem_cons] at known
    rcases known with h|h|h|h|h
    · exact False.elim (ne.2.2.1 (back.symm.trans (congrArg m h)))
    · exact False.elim (ne.2.2.2 (back.symm.trans (congrArg m h)))
    · exact False.elim (ne.1 (back.symm.trans ((congrArg m h).trans mia)))
    · exact False.elim (ne.2.1 (back.symm.trans ((congrArg m h).trans mib)))
    · exact h
  obtain ⟨v,walk⟩ := cycle
  change DualWalk m face v (a::(p++b::(q++m a::(r++m b::s)))) v at walk
  have ea := walk.head_eq
  obtain ⟨vb,wp,wb⟩ := walk.tail.cut
  rw [wb.head_eq] at wp
  obtain ⟨vA,wq,wA⟩ := wb.tail.cut
  rw [wA.head_eq] at wq
  obtain ⟨vB,wr,wB⟩ := wA.tail.cut
  rw [wB.head_eq,mia] at wr
  have ws := wB.tail
  rw [mib,ea] at ws
  -- Sew the four surviving walks in the order P,S,R,Q.
  let seeds := [face (m a)]
  have start : DualReach m face seeds rest (face (m a)) := .seed (by simp [seeds])
  have chainP := dual_visits wp start (fun x h => by simp [rest,h])
  have chainS := dual_visits ws chainP.1 (fun x h => by simp [rest,h])
  have chainR := dual_visits wr chainS.1 (fun x h => by simp [rest,h])
  have chainQ := dual_visits wq chainR.1 (fun x h => by simp [rest,h])
  have all (v) (hv : v ∈ faces) : DualReach m face seeds rest v := by
    obtain ⟨x,hx,rfl⟩ := seen v hv
    simp only [alternatingWord,List.mem_cons,List.mem_append] at hx
    rcases hx with e|hp|e|hq|e|hr|e|hs
    · subst x; exact chainS.1
    · exact chainP.2 x hp
    · subst x; exact chainP.1
    · exact chainQ.2 x hq
    · subst x; exact start
    · exact chainR.2 x hr
    · subst x; exact chainR.1
    · exact chainS.2 x hs
  have bound := dual_size_bound faces unique seeds rest hn.2.2.2.2 paired
    (fun x h => inv x (incl x h)) all
  simp [seeds,rest] at bound
  simp [alternatingWord]; omega

/-- The Euler face count of a one-disk map rules out interleaving chords.
A four-endpoint crossing would leave a connected dual after deleting two
whole edges, contradicting the finite connected-graph bound above. -/
theorem euler_noncrossing {A B} [DecidableEq A] [DecidableEq B]
    (m : A → A) (face : A → B) (xs : List A) (faces : List B)
    (cyclic : DualCycle m face xs) (nd : xs.Nodup) (uniq : faces.Nodup)
    (closed : ∀ x ∈ xs, m x ∈ xs) (inv : ∀ x ∈ xs, m (m x) = x)
    (seen : ∀ v ∈ faces, ∃ x ∈ xs, face x = v) (euler : 2*faces.length = xs.length+2) :
    Noncrossing m xs := by
  intro a b alt
  obtain ⟨seg,rest,eqv,alt⟩ := split_first alt
  obtain ⟨p,more,eq1,alt⟩ := split_first alt
  obtain ⟨q,more2,eq2,alt⟩ := split_first alt
  obtain ⟨r,s,eq3,_⟩ := split_first alt
  subst_vars
  let rotated := alternatingWord m a b p q r (s++seg)
  have perm : (seg ++ a::(p++b::(q++m a::(r++m b::s)))).Perm rotated := by
    apply List.perm_iff_count.mpr; intro k
    simp [rotated,alternatingWord,List.count_cons]; omega
  have cc : DualCycle m face rotated := by
    simpa [rotated,alternatingWord,List.append_assoc] using dual_rotate cyclic
  have bound := crossing_dual_bound m face a b p q r (s++seg) rotated rfl cc
    (perm.nodup nd) (fun x h => perm.mem_iff.mp (closed x (perm.mem_iff.mpr h)))
    (fun x h => inv x (perm.mem_iff.mpr h)) faces uniq
    (fun v hv => by obtain ⟨x,hx,eqv⟩ := seen v hv; exact ⟨x,perm.mem_iff.mp hx,eqv⟩)
  have len := perm.length_eq
  omega

end DiceReduction.Plane