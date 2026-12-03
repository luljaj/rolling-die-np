import DiceReduction.CandidateRows

namespace DiceReduction.StrandCounts
open Strip

abbrev Row := List Bool
abbrev History := List Row
abbrev Chosen := Gate × Bool

def pairedRows : Nat → List Row
  | 0 => [[]]
  | k+1 => (pairedRows k).map (false::false::·) ++ (pairedRows k).map (true::true::·)

theorem paired_length {k : Nat} {row : Row} (h : row ∈ pairedRows k) : row.length=2*k := by
  induction k generalizing row with
  | zero =>
    have eq : row=[] := by simpa [pairedRows] using h
    simp [eq]
  | succ k ih =>
    rcases List.mem_append.mp h with l | l <;> obtain ⟨r,hr,rfl⟩ := List.mem_map.mp l <;>
      simp [ih hr,Nat.mul_succ]

private theorem cons_nodup {α : Type} {xs : List (List α)} (h : xs.Nodup) (v : α) :
    (xs.map (v::·)).Nodup :=
  List.pairwise_map.mpr (h.imp (fun ne e => ne (List.cons.inj e).2))

theorem paired_nodup (k : Nat) : (pairedRows k).Nodup := by
  induction k with
  | zero => simp [pairedRows]
  | succ k ih =>
    apply List.pairwise_append.mpr
    have nd (b : Bool) : ((pairedRows k).map (b::b::·)).Nodup :=
      List.pairwise_map.mpr (ih.imp (fun ne e => ne (List.cons.inj (List.cons.inj e).2).2))
    refine ⟨nd _,nd _,?_⟩
    intro x hx y hy
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    simp

theorem top_count (k : Nat) (row : Row) :
    bank 0 k emptyState row = if row ∈ pairedRows k then 1 else 0 := by
  induction k generalizing row with
  | zero => cases row <;> simp [pairedRows,bank,emptyState]
  | succ k ih =>
    cases row with
    | nil => simp [bank,atLane,cup,pairedRows]
    | cons a t =>
      cases t with
      | nil => simp [bank,atLane,cup,pairedRows]
      | cons b t => cases a <;> cases b <;> simp [bank,atLane,cup,pairedRows,ih]

theorem close_sum (k : Nat) (f : State) : close k f = ((pairedRows k).map f).sum := by
  have add (a b : List Nat) : (a++b).sum = a.sum+b.sum := by
    induction a with
    | nil => simp
    | cons _ _ ih => simp [ih,Nat.add_assoc]
  induction k generalizing f with
  | zero => simp [close,pairedRows]
  | succ k ih => simp [close,pairedRows,ih,List.map_map,Function.comp_def,add]

def withModes : List Bool → List Gate → List Chosen
  | _, [] => []
  | bs, g::gs => (g,bs.headD false)::withModes (gateBits bs g) gs

def advance : List Chosen → State → State
  | [], f => f
  | (g,m)::gs,f => advance gs (applyGate m switchAction g f)

theorem withModes_run (bs : List Bool) (gs : List Gate) (f : State) :
    advance (withModes bs gs) f = gateRun bs gs f := by
  induction gs generalizing bs f with
  | nil => rfl
  | cons _ _ ih => exact ih _ _

theorem advance_append (a b : List Chosen) (f : State) :
    advance (a++b) f = advance b (advance a f) := by
  induction a generalizing f with
  | nil => rfl
  | cons x a ih => exact ih _

/-- Reverse-chronological complete boundary histories with the indicated
    last (bottommost) row. One entry per cut, including the top and bottom. -/
def histories (k : Nat) : List Chosen → Row → List History
  | [], y => if y ∈ pairedRows k then [[y]] else []
  | (g,m)::more, y => (previous g m y).flatMap fun x => (histories k more x).map (y::·)

theorem history_head {k : Nat} (ops : List Chosen) {y : Row} {h : History}
    (hp : h ∈ histories k ops y) : h.head? = some y := by
  cases ops with
  | nil =>
    by_cases top : y ∈ pairedRows k
    · simp [histories,top] at hp; simp [hp]
    · simp [histories,top] at hp
  | cons step more =>
    obtain ⟨_,_,hs⟩ := List.mem_flatMap.mp hp
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hs
    rfl

theorem histories_nodup (k : Nat) (ops : List Chosen) (y : Row) :
    (histories k ops y).Nodup := by
  induction ops generalizing y with
  | nil => by_cases top : y∈pairedRows k <;> simp [histories,top]
  | cons step more ih =>
    rcases step with ⟨g,m⟩
    apply List.pairwise_flatMap.mpr
    refine ⟨fun x _ => cons_nodup (ih x) y, (previous_nodup g m y).imp ?_⟩
    intro a b diff s hs t ht eq
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hs
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
    have uv := (List.cons.inj eq).2
    rw [← uv] at hv
    exact diff (Option.some.inj ((history_head more hu).symm.trans (history_head more hv)))

theorem histories_count (k : Nat) (ops : List Chosen) (y : Row) :
    (histories k ops y).length = advance ops.reverse (bank 0 k emptyState) y := by
  induction ops generalizing y with
  | nil => by_cases eq : y∈pairedRows k <;> simp [histories,advance,top_count,eq]
  | cons step more ih =>
    rcases step with ⟨g,m⟩
    simp [histories,List.length_flatMap,List.reverse_cons,advance_append,advance,previous_sum,ih]

def complete (k : Nat) (ops : List Chosen) : List History := (pairedRows k).flatMap (histories k ops.reverse)

theorem complete_nodup (k : Nat) (ops : List Chosen) : (complete k ops).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun x _ => histories_nodup _ _ _,(paired_nodup k).imp ?_⟩
  intro x y diff h hh h' hh' eq
  subst h'
  exact diff (Option.some.inj ((history_head _ hh).symm.trans (history_head _ hh')))

theorem complete_count (k : Nat) (ops : List Chosen) :
    (complete k ops).length = close k (advance ops (bank 0 k emptyState)) := by
  simp [complete,close_sum,List.length_flatMap,histories_count]

def consistent (k : Nat) : List Chosen → History → Prop
  | [], [t] => t ∈ pairedRows k
  | (g,m)::gs, y::x::xs => x ∈ previous g m y ∧ consistent k gs (x::xs)
  | _,_ => False

theorem histories_spec (k : Nat) (ops : List Chosen) (y : Row) (rs : History) :
    (y::rs) ∈ histories k ops y ↔ consistent k ops (y::rs) := by
  induction ops generalizing y rs with
  | nil => cases rs <;> by_cases eq : y∈pairedRows k <;> simp [histories,consistent,eq]
  | cons step more ih =>
    obtain ⟨g,m⟩ := step
    cases rs with
    | nil =>
      simp [consistent,histories]
      intro x hx empty
      have h := history_head more empty
      contradiction
    | cons x t =>
      simp only [histories,List.mem_flatMap,List.mem_map,List.cons.injEq,true_and,exists_eq_right,
        consistent]
      constructor
      · rintro ⟨u,hu,rest⟩
        have start := history_head more rest
        have eq : x=u := Option.some.inj start
        subst u
        exact ⟨hu,(ih _ _).mp rest⟩
      · rintro ⟨head,rest⟩
        exact ⟨_,head,(ih _ _).mpr rest⟩

theorem complete_spec (k : Nat) (ops : List Chosen) (x : Row) (rs : History) :
    x::rs ∈ complete k ops ↔ x ∈ pairedRows k ∧ consistent k ops.reverse (x::rs) := by
  constructor
  · intro mem
    obtain ⟨y,hy,hm⟩ := List.mem_flatMap.mp mem
    have eq : x=y := Option.some.inj (history_head _ hm)
    subst y
    exact ⟨hy,(histories_spec _ _ _ _).mp hm⟩
  · rintro ⟨h,ok⟩
    exact List.mem_flatMap.mpr ⟨x,h,(histories_spec _ _ _ _).mpr ok⟩

end DiceReduction.StrandCounts
