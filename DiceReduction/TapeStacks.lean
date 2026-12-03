import DiceReduction.TapeFinite

namespace DiceReduction.Cook.Tape.Stacks

inductive Instr (Q Γ I : Type)
  | choose (left right : Q)
  | push (stack : I) (digit : Γ) (next : Q)
  | pop (stack : I) (next : Option Γ → Q)
  | halt

structure Program (Q Γ I : Type) where
  initial : Q
  accept : Q → Bool
  inputStack : I
  inputDigit : Bool → Γ
  code : Q → Instr Q Γ I

abbrev Memory (Γ I : Type) := I → List Γ

def set [DecidableEq I] (f : I → A) (i : I) (v : A) : I → A :=
  fun j => if j=i then v else f j

def next [DecidableEq I] (P : Program Q Γ I) (q : Q) (m : Memory Γ I) (choice : Bool) :
    Q × Memory Γ I :=
  match P.code q with
  | .choose l r => (if choice then r else l,m)
  | .halt => (q,m)
  | .push i d nq => (nq,set m i (d::m i))
  | .pop i decide => (decide (m i).head?,set m i (m i).tail)

inductive Control (Q : Type)
  | init | ready (q : Q) | seek (q : Q) | erase (q : Q) | home (q : Q)
deriving DecidableEq

def controls (qs : Listing Q) : Listing (Control Q) :=
  ⟨.init :: (qs.values.flatMap fun q => [.ready q,.seek q,.erase q,.home q]),fun c => by
    cases c <;> simp [qs.complete]⟩

abbrev Cell (Γ I : Type) := Bool × (I → Option Γ)

def put [DecidableEq I] (c : Cell Γ I) (i : I) (d : Option Γ) : Cell Γ I := (c.1,set c.2 i d)

def machine [DecidableEq I] (P : Program Q Γ I) : Machine (Control Q) (Cell Γ I) where
  initial := .init
  accept
    | .ready q => P.accept q
    | _ => false
  blank := (false, fun _ => none)
  inputSymbol b := (false,set (fun _ => none) P.inputStack (some (P.inputDigit b)))
  transition state c choice := match state with
    | .init => (.ready P.initial,(true,c.2),.stay)
    | .ready q => match P.code q with
      | .choose l r => (.ready (if choice then r else l),c,.stay)
      | .halt => (.ready q,c,.stay)
      | _ => (.seek q,c,.stay)
    | .seek q => match P.code q with
      | .push i d nq =>
        if (c.2 i).isSome then (.seek q,c,.right) else (.home nq,put c i (some d),.stay)
      | .pop i branch =>
        if (c.2 i).isSome then (.seek q,c,.right) else
        if c.1 then (.home (branch none),c,.stay) else (.erase q,c,.left)
      | _ => (.ready q,c,.stay)
    | .erase q => match P.code q with
      | .pop i branch => (.home (branch (c.2 i)),put c i none,.stay)
      | _ => (.ready q,c,.stay)
    | .home q => if c.1 then (.ready q,c,.stay) else (.home q,c,.left)

def view (m : Memory Γ I) (j : Nat) : Cell Γ I := (decide (j=0),fun i => (m i).reverse[j]?)
def snap (q : Control Q) (m : Memory Γ I) (h : Nat) : Snapshot (Control Q) (Cell Γ I) :=
  ⟨q,h,view m⟩

private theorem no_write {P : Machine Q Γ} {s : Snapshot Q Γ} {b q motion}
    (h : P.transition s.state (s.tape s.head) b = (q,s.tape s.head,motion)) :
    P.step s b = ⟨q,motion.move s.head,s.tape⟩ := by
  simp only [Machine.step,h,Snapshot.mk.injEq,true_and]
  funext j
  by_cases eq : j=s.head <;> simp [eq]

private theorem written {P : Machine Q Γ} {s : Snapshot Q Γ} {b q d motion}
    (h : P.transition s.state (s.tape s.head) b = (q,d,motion)) :
    P.step s b = ⟨q,motion.move s.head,fun j => if j=s.head then d else s.tape j⟩ := by
  simp only [Machine.step,h]

private theorem view_push [DecidableEq I] (m : Memory Γ I) (i : I) (v : Γ) (j : Nat) :
    view (set m i (v::m i)) j =
      if j=(m i).length then put (view m j) i (some v) else view m j := by
  by_cases eq : j=(m i).length
  · subst j
    simp only [ite_true,if_pos rfl,view,put,Prod.mk.injEq,true_and]
    funext k
    by_cases h : k=i <;> simp [set,h,List.getElem?_append]
  · simp only [if_neg eq,view,Prod.mk.injEq,true_and]
    funext k
    by_cases h : k=i
    · subst k
      by_cases lo : j < (m i).length
      · simp [set,List.getElem?_append,lo]
      · have too : (m i).length < j := by omega
        simp [set,List.getElem?_append,lo,List.getElem?_eq_none_iff.mpr (by simp; omega :
          (m i).reverse.length ≤ j),show j-(m i).length ≠ 0 by omega]
    · simp [set,h]

/-- Deterministic internal clocks between boundary states. Each intermediate
state is nonaccepting, and the supplied sequence of nondeterministic bits is
irrelevant until the next simulated source instruction. -/
inductive Drift (M : Machine Q Γ) (target : Snapshot Q Γ) : Snapshot Q Γ → Nat → Prop
  | stop : Drift M target target 0
  | move {s t n} : M.accept s.state = false → (∀ choice, M.step s choice = t) →
      Drift M target t n → Drift M target s (n+1)

private theorem home_drift [DecidableEq I] (P : Program Q Γ I) (m : Memory Γ I) (q : Q) (j : Nat) :
    Drift (machine P) (snap (.ready q) m 0) (snap (.home q) m j) (j+1) := by
  induction j with
  | zero => exact .move rfl (fun b => no_write rfl) .stop
  | succ j ih => exact .move rfl (fun b => no_write rfl) ih

private theorem seek_drift [DecidableEq I] (P : Program Q Γ I) (m : Memory Γ I) (q : Q)
    (i : I) (searching : (∃ d nq, P.code q = .push i d nq) ∨ (∃ branch, P.code q = .pop i branch))
    (j rest : Nat) (size : j+rest = (m i).length)
    (finish : Drift (machine P) target (snap (.seek q) m (m i).length) n) :
    Drift (machine P) target (snap (.seek q) m j) (n+rest) := by
  induction rest generalizing j with
  | zero => simp at size; simpa [size] using finish
  | succ rest ih =>
    have lo : j < (m i).reverse.length := by simp; omega
    have isSome : ((m i).reverse[j]?).isSome = true := by simp [List.getElem?_eq_getElem lo]
    refine .move rfl ?_ (ih (j+1) (by omega))
    intro choice
    apply no_write (motion:=.right)
    rcases searching with ⟨d,nq,h⟩ | ⟨branch,h⟩ <;> simp [machine,snap,view,h,isSome]

private theorem push_tail [DecidableEq I] (P : Program Q Γ I) (m : Memory Γ I) (q nq : Q) (i : I)
    (d : Γ) (instr : P.code q = .push i d nq) :
    Drift (machine P) (snap (.ready nq) (set m i (d::m i)) 0)
      (snap (.seek q) m (m i).length) ((m i).length+2) := by
  refine .move rfl ?_ (home_drift P _ nq (m i).length)
  intro choice
  have outside : (m i).reverse[(m i).length]? = none := List.getElem?_eq_none_iff.mpr (by simp)
  have wr : (machine P).transition (.seek q) (view m (m i).length) choice =
      (.home nq,put (view m (m i).length) i (some d),.stay) := by simp [machine,view,instr,outside]
  rw [written wr]
  congr 1
  funext j
  by_cases eq : j=(m i).length
  · simp [snap,view_push,eq]
  · simp [snap,view_push,eq]

private theorem set_self_at [DecidableEq I] (f : I → A) (i : I) (a : A) (h : f i=a) :
    set f i a = f := by
  funext j
  by_cases eq : j=i <;> simp [set,eq,h]

private theorem pop_empty [DecidableEq I] (P : Program Q Γ I) (m : Memory Γ I) (q : Q)
    (i : I) (branch : Option Γ → Q) (instr : P.code q = .pop i branch) (empty : m i = []) :
    Drift (machine P) (snap (.ready (branch none)) m 0) (snap (.seek q) m 0) 2 := by
  refine .move rfl ?_ (home_drift P m _ 0)
  intro choice
  apply no_write (motion:=.stay)
  simp [machine,snap,view,empty,instr]

private theorem pop_full [DecidableEq I] (P : Program Q Γ I) (m : Memory Γ I) (q : Q)
    (i : I) (branch : Option Γ → Q) (instr : P.code q = .pop i branch)
    (full : m i = v::rest) :
    Drift (machine P) (snap (.ready (branch (some v))) (set m i rest) 0)
      (snap (.seek q) m (m i).length) (rest.length+3) := by
  let m' := set m i rest
  have newi : m' i=rest := by simp [m',set]
  have orig : set m' i (v::m' i) = m := by
    funext j
    by_cases eq : j=i <;> simp [m',set,eq,full]
  have old (j : Nat) := view_push m' i v j
  simp only [orig] at old
  simp only [newi] at old
  have see : (view m rest.length).2 i = some v := by simp [old,put,set]
  have clear : put (view m rest.length) i none = view m' rest.length := by
    simp only [old,if_pos rfl,put,view,Prod.mk.injEq,true_and]
    funext j
    by_cases eq : j=i
    · simp [set,eq,newi]
    · simp [m',set,eq]
  have erase : ∀ b, (machine P).step (snap (.erase q) m rest.length) b =
      snap (.home (branch (some v))) m' rest.length := by
    intro b
    have wr : (machine P).transition (.erase q) (view m rest.length) b =
        (.home (branch (some v)),put (view m rest.length) i none,.stay) := by
      simp only [machine,instr,see]
    rw [written wr]
    congr 1
    funext j
    by_cases eq : j=rest.length
    · simpa [snap,eq] using clear
    · simp [snap,eq,old]
  have between : Drift (machine P) (snap (.ready (branch (some v))) m' 0)
      (snap (.erase q) m rest.length) (rest.length+2) :=
    .move rfl erase (home_drift P m' _ _)
  refine .move rfl ?_ between
  intro b
  have wt : (machine P).transition (.seek q) (view m (m i).length) b =
      (.erase q,view m (m i).length,.left) := by
    simp [machine,instr,view,full]
  simpa [snap,Motion.move,full] using no_write (s:=snap (.seek q) m (m i).length) wt

/-- One real stack instruction, for any nondeterministic choice, is one
dispatch followed by at most two scans of the selected track. No state
inside either scan can accept. -/
theorem instruction [DecidableEq I] (P : Program Q Γ I) (q : Q) (m : Memory Γ I) (choice : Bool)
    (small : ∀ i, (m i).length ≤ size) :
    let out := next P q m choice
    ∃ t ≤ 2*size+3, Drift (machine P) (snap (.ready out.1) out.2 0)
      ((machine P).step (snap (.ready q) m 0) choice) t := by
  cases h : P.code q with
  | halt =>
    have dispatch : (machine P).step (snap (.ready q) m 0) choice = snap (.ready q) m 0 :=
      no_write (motion:=.stay) (by simp [machine,snap,h])
    exact ⟨0,Nat.zero_le _,by simpa [next,h,dispatch] using (Drift.stop (M:=machine P) (target:=snap (.ready q) m 0))⟩
  | choose a b =>
    have dispatch : (machine P).step (snap (.ready q) m 0) choice =
        snap (.ready (if choice then b else a)) m 0 :=
      no_write (motion:=.stay) (by simp [machine,snap,h])
    exact ⟨0,Nat.zero_le _,by simpa [next,h,dispatch] using
      (Drift.stop (M:=machine P) (target:=snap (.ready (if choice then b else a)) m 0))⟩
  | push i d nq =>
    have dispatch : (machine P).step (snap (.ready q) m 0) choice = snap (.seek q) m 0 :=
      no_write (motion:=.stay) (by simp [machine,snap,h])
    have r := seek_drift P m q i (.inl ⟨d,nq,h⟩) 0 (m i).length (by simp) (push_tail P m q nq i d h)
    refine ⟨_,?_,by simpa [next,h,dispatch] using r⟩
    have := small i; omega
  | pop i b =>
    have dispatch : (machine P).step (snap (.ready q) m 0) choice = snap (.seek q) m 0 :=
      no_write (motion:=.stay) (by simp [machine,snap,h])
    cases stack : m i with
    | nil =>
      have e := set_self_at m i [] stack
      exact ⟨2,by omega,by simpa [next,h,stack,e,dispatch] using pop_empty P m q i b h stack⟩
    | cons v rest =>
      have r := seek_drift P m q i (.inr ⟨b,h⟩) 0 (m i).length (by simp) (pop_full P m q i b h stack)
      refine ⟨_,?_,by simpa [next,h,stack,dispatch] using r⟩
      have := small i
      simp [stack] at *
      omega

end DiceReduction.Cook.Tape.Stacks
