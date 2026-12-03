import DiceReduction.PlesnikGadgets

namespace DiceReduction.Plesnik
namespace ExclusiveOr

/-- Each allowed combination is witnessed by actual directed paths in the
    eight-vertex realization, with both endpoint pairings fixed by exact_paths. -/
def Realizes (a b : Bool) : Prop :=
  ∃ p q, TwoCover next terminal 0 7 p q ∧ (!p.isEmpty)=a ∧ (!q.isEmpty)=b

theorem realizes_iff (a b : Bool) : Realizes a b ↔ a≠b := by
  constructor
  · rintro ⟨p,q,h,rfl,rfl⟩
    rcases (exact_paths _ _).mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  · intro ne
    cases a <;> cases b
    · contradiction
    · exact ⟨[],bottom,(exact_paths _ _).mpr (Or.inr ⟨rfl,rfl⟩),rfl,rfl⟩
    · exact ⟨top,[],(exact_paths _ _).mpr (Or.inl ⟨rfl,rfl⟩),rfl,rfl⟩
    · contradiction

end ExclusiveOr
namespace Crossing

/-- Figure 5, before expanding the ten horizontal XOR connectors. The central
    vertical XOR has the same two horizontal tracks as Figure 4. Each of its
    four rungs contains two double arcs. Vertices 8+4i,…,11+4i run along
    rung i in its direction of travel. Parallel arcs share the same endpoints.
    Their separate identities are recorded by the choices supplied to row. -/
def next : Fin 24 → List (Fin 24)
  | 0 => [8] | 1 => [0,2] | 2 => [16] | 3 => [2]
  | 4 => [5] | 5 => [12] | 6 => [5,7] | 7 => [20]
  | 8 => [9] | 9 => [10] | 10 => [11] | 11 => [4]
  | 12 => [13] | 13 => [14] | 14 => [15] | 15 => [1]
  | 16 => [17] | 17 => [18] | 18 => [19] | 19 => [6]
  | 20 => [21] | 21 => [22] | 22 => [23] | _ => [3]

def terminal (v : Fin 24) := v==3 || v==4

def top : List (Fin 24) := [0,8,9,10,11,4,5,12,13,14,15,1,2,16,17,18,19,6,7,20,21,22,23,3]
def bottom : List (Fin 24) := [7,20,21,22,23,3,2,16,17,18,19,6,5,12,13,14,15,1,0,8,9,10,11,4]

theorem exact_paths (p q : List (Fin 24)) :
    TwoCover next terminal 0 7 p q ↔ (p=top ∧ q=[]) ∨ (p=[] ∧ q=bottom) := by
  rw [← mem_twoCovers,show twoCovers next terminal 0 7=[([],bottom),(top,[])] by decide]
  simp [and_comm,or_comm]

/-- Which way the rung points determines the order of the top and bottom
    diamonds along its directed traversal. -/
def slot (upper : Bool) (i : Fin 4) : Fin 24 × Fin 24 :=
  let k := 8+4*i.val+(if upper==(i.val%2==0) then 0 else 2)
  (⟨k,by dsimp [k];split <;> omega⟩,⟨k+1,by dsimp [k];split <;> omega⟩)

def active (visits : List (Fin 24)) (upper : Bool) (i : Fin 4) :=
  let e := slot upper i
  usesArc e.1 e.2 visits

theorem all_doubles_used {p q} (h : TwoCover next terminal 0 7 p q) :
    ∀ upper i, active (p++q) upper i=true := by
  rcases (exact_paths _ _).mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide

/-- Five disjoint horizontal XOR couplings run across four double arcs.
    The two labelled sides of each double arc cannot both occur. -/
def row (selected : Fin 4 → Bool) (left right : Bool) (chooseLeft : Fin 4 → Bool) : Prop :=
  let l := fun i => selected i && chooseLeft i
  let r := fun i => selected i && !chooseLeft i
  ExclusiveOr.Realizes left (l 0) ∧ ExclusiveOr.Realizes (r 0) (l 1) ∧
  ExclusiveOr.Realizes (r 1) (l 2) ∧ ExclusiveOr.Realizes (r 2) (l 3) ∧
  ExclusiveOr.Realizes (r 3) right

private theorem row_wiring {selected : Fin 4 → Bool} (used : ∀ i, selected i=true) (a b : Bool) :
    (∃ choose, row selected a b choose) ↔ a≠b := by
  simp only [row,used,Bool.true_and,ExclusiveOr.realizes_iff]
  constructor
  · rintro ⟨f,h1,h2,h3,h4,h5⟩
    cases a <;> cases b <;> cases f 0 <;> cases f 1 <;> cases f 2 <;> cases f 3 <;> simp_all
  · intro ne
    refine ⟨fun _ => !a,?_⟩
    cases a <;> cases b <;> simp_all

def Realizes (north south west₁ east₁ west₂ east₂ : Bool) : Prop :=
  ∃ p q, TwoCover next terminal 0 7 p q ∧ (!p.isEmpty)=north ∧ (!q.isEmpty)=south ∧
    (∃ upper, row (active (p++q) true) west₁ east₁ upper) ∧
    (∃ lower, row (active (p++q) false) west₂ east₂ lower)

/-- Exactly the three independent XOR relations drawn on the left of
    Figure 5, including all eight settings of their three free bits.
    Each horizontal coupling is interpreted by the concrete Figure 4 paths. -/
theorem exact_crossing (north south west₁ east₁ west₂ east₂ : Bool) :
    Realizes north south west₁ east₁ west₂ east₂ ↔
      north≠south ∧ west₁≠east₁ ∧ west₂≠east₂ := by
  constructor
  · rintro ⟨p,q,h,rfl,rfl,upper,lower⟩
    refine ⟨?_,(row_wiring (all_doubles_used h true) _ _).mp upper,
      (row_wiring (all_doubles_used h false) _ _).mp lower⟩
    rcases (exact_paths _ _).mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  · rintro ⟨v,h₁,h₂⟩
    have rows {p q} (h : TwoCover next terminal 0 7 p q) := And.intro
      ((row_wiring (all_doubles_used h true) _ _).mpr h₁)
      ((row_wiring (all_doubles_used h false) _ _).mpr h₂)
    cases north <;> cases south
    · contradiction
    · have h := (exact_paths [] bottom).mpr (Or.inr ⟨rfl,rfl⟩)
      exact ⟨[],bottom,h,rfl,rfl,rows h⟩
    · have h := (exact_paths top []).mpr (Or.inl ⟨rfl,rfl⟩)
      exact ⟨top,[],h,rfl,rfl,rows h⟩
    · contradiction

end Crossing
end DiceReduction.Plesnik
