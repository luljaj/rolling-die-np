import DiceReduction.BoardStackRound

namespace DiceReduction.BoardStack
open Cook.Tape.Stacks Cmd DiceSwitch

/-- Properties of the future suffix of the route at an instruction boundary. -/
structure Segment (p : InitialFaces) (b : Board) (used : List Square) (vs : List Visit) : Prop where
  inside : ∀ v∈vs, b.inside v.square
  fresh : ∀ v∈vs, v.square∉used
  labels : ∀ v∈vs, (p.mark (pose v.orientation)).top=b.label v.square
  nodup : (vs.map Visit.square).Nodup
  moves : Consecutive LegalMove vs

private theorem Segment.tail {p b used v u vs} (h : Segment p b used (v::u::vs)) :
    Segment p b (v.square::used) (u::vs) := by
  have nd := List.nodup_cons.mp h.nodup
  refine ⟨fun a ha => h.inside a (List.mem_cons_of_mem _ ha),?_,
    fun a ha => h.labels a (List.mem_cons_of_mem _ ha),nd.2,h.moves.2⟩
  intro a ha mem
  rcases List.mem_cons.mp mem with eq | old
  · exact nd.1 (List.mem_map.mpr ⟨_,ha,eq⟩)
  · exact h.fresh a (List.mem_cons_of_mem _ ha) old

private theorem Segment.prepend {p b used v u vs} (h : Segment p b (v.square::used) (u::vs))
    (ins : b.inside v.square) (fresh : v.square∉used)
    (label : (p.mark (pose v.orientation)).top=b.label v.square) (move : LegalMove v u) :
    Segment p b used (v::u::vs) := by
  refine ⟨?_,?_,?_,List.nodup_cons.mpr ⟨?_,h.nodup⟩,⟨move,h.moves⟩⟩
  · intro a ha; rcases List.mem_cons.mp ha with rfl | ha; exact ins; exact h.inside a ha
  · intro a ha; rcases List.mem_cons.mp ha with rfl | ha
    · exact fresh
    · exact fun x => h.fresh _ ha (List.mem_cons_of_mem _ x)
  · intro a ha; rcases List.mem_cons.mp ha with rfl | ha; exact label; exact h.labels a ha
  · intro mem
    obtain ⟨a,ha,eq⟩ := List.mem_map.mp mem
    exact h.fresh a ha (List.mem_cons.mpr (.inl eq))

theorem walking_sound (p : InitialFaces) {L : Layout} {used : List Square} {s : Store}
    (world : World L used s) (run : Eval (.loop (walkBody p) q) s t () last) :
    ∃ tail, (current L.board s q::tail).length=s.remaining ∧
      Segment p L.board used (current L.board s q::tail) := by
  rcases unloop run with one | ⟨n,k,z,mid,_,step,more⟩
  · obtain ⟨inside,fresh,label,finish⟩ := round_sound p world one
    exact ⟨[],finish.symm,⟨by simpa,by simpa,by simpa [current],by simp,trivial⟩⟩
  · obtain ⟨inside,fresh,label,remain,w2,advance⟩ := round_sound p world step
    have old := world.tokens
    have new := w2.tokens
    simp only [List.length_cons] at new
    have shorter : mid.remaining<s.remaining := by omega
    obtain ⟨tail,sz,seg⟩ := walking_sound p w2 more
    let v := current L.board mid z
    have vin := seg.inside v List.mem_cons_self
    have adj := advance v.square vin (linear_at ..).symm
    refine ⟨v::tail,?_,seg.prepend inside fresh label adj⟩
    simp only [List.length_cons] at sz ⊢
    omega
termination_by s.remaining

theorem walking_complete (p : InitialFaces) {L : Layout} (v : Visit) (vs : List Visit)
    (world : World L used s) (atV : index s=linear L.board v.square)
    (len : (v::vs).length=s.remaining) (valid : Segment p L.board used (v::vs)) :
    ∃ t ≤ (v::vs).length*roundBound L, ∃ last, Eval (.loop (walkBody p) v.orientation) s t () last := by
  induction vs generalizing v used s with
  | nil =>
    have last := round_last p world v (valid.inside _ List.mem_cons_self) atV
      (valid.fresh _ List.mem_cons_self) (valid.labels _ List.mem_cons_self) len.symm
    obtain ⟨n,hn,m,r⟩ := last
    exact ⟨n,by simpa using hn,m,.done r⟩
  | cons u us ih =>
    obtain ⟨j,hj,mid,step,ww,atU⟩ := round_next p world v u (valid.inside v List.mem_cons_self) atV
      (valid.fresh v List.mem_cons_self) (valid.labels v List.mem_cons_self)
      (valid.inside u (by simp)) valid.moves.1 (by simp at len; omega)
    have old := world.tokens
    have new := ww.tokens
    simp only [List.length_cons] at new len
    have sz : (u::us).length=mid.remaining := by simp; omega
    obtain ⟨k,hk,last,tail⟩ := ih u ww atU sz valid.tail
    exact ⟨k+j,by rw [List.length_cons,Nat.succ_mul]; omega,last,.more step tail⟩

private theorem change_moves {vs : List Visit} {r q : Visit → Visit → Prop}
    (equiv : ∀ a b, r a b ↔ q a b) : Consecutive r vs ↔ Consecutive q vs := by
  match vs with
  | [] | [_] => rfl
  | _::_::_ => exact and_congr (equiv ..) (change_moves equiv)

private theorem cover_by_length {A : Type} [DecidableEq A] {xs ys : List A}
    (unique : xs.Nodup) (sub : xs ⊆ ys) (size : xs.length=ys.length) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil => simpa using size.symm
  | cons a xs ih =>
    have mem := sub List.mem_cons_self
    apply List.cons_perm_iff_perm_erase.mpr
    refine ⟨mem,ih (List.nodup_cons.mp unique).2 ?_ ?_⟩
    · intro x hx
      have ne : x≠a := by rintro rfl; exact (List.nodup_cons.mp unique).1 hx
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem _ hx))
    · simp [List.length_erase_of_mem mem]
      simp at size; omega

theorem marked_iff_segment (p : InitialFaces) (std : p.standard) (b : Board) (vs : List Visit) :
    MarkedRoute p b vs ↔ vs.length=b.digits.length ∧ Segment p b [] vs := by
  constructor
  · intro r
    refine ⟨?_,⟨?_,by simp,r.labels,r.squares.nodup_iff.mpr b.squares_nodup,
      (change_moves (marked_step_iff std)).mp r.moves⟩⟩
    · simpa only [List.length_map,b.squares_length,←b.size_eq] using r.squares.length_eq
    · intro v hv
      exact (b.mem_squares _).mp (r.squares.mem_iff.mp (List.mem_map.mpr ⟨v,hv,rfl⟩))
  · rintro ⟨len,h⟩
    refine ⟨cover_by_length h.nodup ?_ (by simp [len,b.squares_length,b.size_eq]),h.labels,
      (change_moves (marked_step_iff std)).mpr h.moves⟩
    intro v hv
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
    exact (b.mem_squares _).mpr (h.inside u hu)

end DiceReduction.BoardStack
