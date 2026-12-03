import DiceReduction.TapeStacks

namespace DiceReduction.Cook.Tape

def follow (M : Machine Q Γ) : Snapshot Q Γ → List Bool → Snapshot Q Γ
  | s,[] => s
  | s,b::bits => follow M (M.step s b) bits

theorem follow_append (M : Machine Q Γ) (s : Snapshot Q Γ) (bs cs : List Bool) :
    follow M s (bs++cs) = follow M (follow M s bs) cs := by
  induction bs generalizing s with
  | nil => rfl
  | cons b bs ih => exact ih _

def choiceBits (c : Nat → Bool) : Nat → List Bool
  | 0 => []
  | k+1 => choiceBits c k ++ [c k]

@[simp] theorem prefix_length (c : Nat → Bool) (n : Nat) : (choiceBits c n).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [choiceBits,ih]

private theorem prefix_index (c : Nat → Bool) (k i : Nat) (h : i<k) :
    (choiceBits c k)[i]'(by simp [h]) = c i := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases lo : i<k
    · simp [choiceBits,List.getElem_append_left (show i<(choiceBits c k).length by simpa using lo),ih lo]
    · have same : i=k := by omega
      subst i; simp [choiceBits,List.getElem_append_right]

theorem prefix_choices (bs : List Bool) :
    choiceBits (fun i => bs[i]?.getD false) bs.length = bs := by
  apply List.ext_getElem
  · simp
  · intro i _ hi; simp [prefix_index _ _ _ hi,List.getElem?_eq_getElem hi]

theorem execute_prefix (M : Machine Q Γ) (x : List Bool) (c : Nat → Bool) (t : Nat) :
    M.execute x c t = follow M (M.start x) (choiceBits c t) := by
  induction t with
  | zero => rfl
  | succ t ih => simp [Machine.execute,ih,choiceBits,follow_append,follow]

theorem accepts_iff_words [DecidableEq Q] [DecidableEq Γ] (M : Machine Q Γ)
    (qs : Listing Q) (gs : Listing Γ) (x : List Bool) (bound : Nat) :
    (M.compile qs gs).acceptsBy x bound ↔
      ∃ bs : List Bool, bs.length ≤ bound ∧ M.accept (follow M (M.start x) bs).state = true := by
  constructor
  · rintro ⟨choice,t,ht,accept⟩
    refine ⟨choiceBits choice t,by simpa using ht,?_⟩
    rw [compile_execute] at accept
    simpa [Machine.compile,Snapshot.encode,execute_prefix] using accept
  · rintro ⟨bs,ht,h⟩
    refine ⟨(fun i => bs[i]?.getD false),bs.length,ht,?_⟩
    rw [compile_execute]
    simpa [Machine.compile,Snapshot.encode,execute_prefix,prefix_choices] using h

namespace Stacks

def initialMemory [DecidableEq I] (P : Program Q Γ I) (x : List Bool) : Memory Γ I :=
  set (fun _ => []) P.inputStack (x.map P.inputDigit).reverse

theorem initial_step [DecidableEq I] (P : Program Q Γ I) (x : List Bool) (choice : Bool) :
    (machine P).step ((machine P).start x) choice = snap (.ready P.initial) (initialMemory P x) 0 := by
  let tape := ((machine P).start x).tape
  change (Snapshot.mk (Control.ready P.initial) 0 (fun j =>
    if j=0 then (true,(tape 0).2) else tape j)) = _
  apply congrArg (Snapshot.mk (Control.ready P.initial) 0)
  dsimp only [tape,Machine.start, machine, snap]
  funext j
  apply Prod.ext
  · by_cases eq : j=0
    · simp [eq,view]
    · cases e : x[j]? <;> simp [eq,e,view]
  · funext i
    by_cases hi : i=P.inputStack <;> by_cases hj : j=0 <;>
      simp [view,initialMemory,set,hi,hj,List.getElem?_map] <;>
      first | (cases e : x[0]? <;> simp [e,hi,set]) | (cases e : x[j]? <;> simp [e,hi,set])

inductive SourceRun [DecidableEq I] (P : Program Q Γ I) (start : Q × Memory Γ I) :
    Nat → Q × Memory Γ I → Prop
  | root : SourceRun P start 0 start
  | more {t s} : SourceRun P start t s → (b : Bool) → SourceRun P start (t+1) (next P s.1 s.2 b)

private theorem lengths_next [DecidableEq I] (P : Program Q Γ I) (s : Q × Memory Γ I) (b : Bool)
    (old : ∀ i, (s.2 i).length ≤ size) (i : I) :
    ((next P s.1 s.2 b).2 i).length ≤ size+1 := by
  cases h : P.code s.1 with
  | halt | choose => simp [next,h]; have := old i; omega
  | push j d q =>
    by_cases eq : i=j
    · subst i; simpa [next,h,set] using old j
    · simpa [next,h,set,eq] using Nat.le_succ_of_le (old i)
  | pop j branch =>
    by_cases eq : i=j
    · subst i; have := old j; simp [next,h,set]; omega
    · simpa [next,h,set,eq] using Nat.le_succ_of_le (old i)

private theorem source_size [DecidableEq I] (P : Program Q Γ I) (s0 : Q × Memory Γ I)
    (small : ∀ i, (s0.2 i).length ≤ size) (r : SourceRun P s0 t s) :
    ∀ i, (s.2 i).length ≤ size+t := by
  induction r with
  | root => simpa using small
  | more prev b ih => intro i; exact lengths_next _ _ _ ih i

private theorem Drift.follow {M : Machine Q Γ} (r : Drift M t s n) :
    Tape.follow M s (List.replicate n false) = t := by
  induction r with
  | stop => rfl
  | move _ step _ ih => simpa [List.replicate_succ,Tape.follow,step] using ih

/-- A failed attempt to halt partway through an internal scan cannot witness
acceptance. Any accepting continuation first reaches the next boundary. -/
private theorem Drift.skip {M : Machine Q Γ} (r : Drift M t s n) (bs : List Bool)
    (yes : M.accept (Tape.follow M s bs).state=true) :
    ∃ cs, cs.length ≤ bs.length ∧ Tape.follow M s bs=Tape.follow M t cs := by
  induction r generalizing bs with
  | stop => exact ⟨_,Nat.le_refl _,rfl⟩
  | move no step _ ih =>
    cases bs with
    | nil => simp [Tape.follow,no] at yes
    | cons b bs =>
      obtain ⟨cs,hc,e⟩ := ih bs (by simpa [Tape.follow,step] using yes)
      exact ⟨cs,by simp; omega,by simpa [Tape.follow,step] using e⟩

theorem source_to_tape [DecidableEq I] (P : Program Q Γ I) (s0 : Q × Memory Γ I)
    (small : ∀ i, (s0.2 i).length ≤ size) (r : SourceRun P s0 t s) :
    ∃ bs, bs.length ≤ t*(2*(size+t)+4) ∧
      follow (machine P) (snap (.ready s0.1) s0.2 0) bs = snap (.ready s.1) s.2 0 := by
  induction r with
  | root => exact ⟨[],Nat.zero_le _,rfl⟩
  | @more j s r b ih =>
    obtain ⟨bs,hb,e⟩ := ih
    obtain ⟨k,hk,micro⟩ := instruction P s.1 s.2 b (source_size P s0 small r)
    refine ⟨bs++(b::List.replicate k false),?_,?_⟩
    · simp only [List.length_append,List.length_cons,List.length_replicate]
      have mul := Nat.mul_le_mul_left j (show 2*(size+j)+4 ≤ 2*(size+(j+1))+4 by omega)
      have eq : (j+1)*(2*(size+(j+1))+4) = j*(2*(size+(j+1))+4)+(2*(size+(j+1))+4) := Nat.succ_mul ..
      omega
    · simpa only [follow_append,e,follow] using micro.follow

private theorem trace_append [DecidableEq I] {P : Program Q Γ I}
    (l : SourceRun P start u s) (r : SourceRun P s v fin) : SourceRun P start (u+v) fin := by
  induction r with
  | root => exact l
  | more _ b ih => exact .more ih b

theorem tape_to_source [DecidableEq I] (P : Program Q Γ I) (s0 : Q × Memory Γ I)
    (small : ∀ i, (s0.2 i).length ≤ size) (bs : List Bool)
    (yes : (machine P).accept (follow (machine P) (snap (.ready s0.1) s0.2 0) bs).state=true) :
    ∃ t s, SourceRun P s0 t s ∧ P.accept s.1=true := by
  match bs with
  | [] => exact ⟨0,s0,.root,yes⟩
  | b::bs =>
    obtain ⟨_,_,micro⟩ := instruction P s0.1 s0.2 b small
    obtain ⟨cs,hc,e⟩ := micro.skip bs yes
    let out := next P s0.1 s0.2 b
    have ac : (machine P).accept (follow (machine P) (snap (.ready out.1) out.2 0) cs).state=true := by
      rw [←e]; exact yes
    obtain ⟨t,s,r,a⟩ := tape_to_source P out (lengths_next P s0 b small) cs ac
    exact ⟨1+t,s,trace_append (.more .root b) r,a⟩
termination_by bs.length
decreasing_by simp; omega

end Stacks
end DiceReduction.Cook.Tape
