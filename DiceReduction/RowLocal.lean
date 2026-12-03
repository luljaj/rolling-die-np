import DiceReduction.NetworkDegree
import DiceReduction.Histories

namespace DiceReduction.Network
open DiceSwitch Printer Strip StrandCounts

def slice (f : Nat → Bool) (a n : Nat) : Row := (List.range' a n).map f
def boundaryRow (c : Port → Bool) (w y : Nat) : Row := slice (fun x => c (.seam y x)) 0 w

@[simp] theorem slice_length (f : Nat → Bool) (a n : Nat) : (slice f a n).length = n := by
  simp [slice]

theorem slice_split (f : Nat → Bool) (a n k : Nat) :
    slice f a (n+k) = slice f a n ++ slice f (a+n) k := by
  simp only [slice,← List.map_append]
  rw [List.range'_append_1]

theorem equal_slices (f g : Nat → Bool) (a n : Nat) : slice f a n = slice g a n ↔
    ∀ x, a ≤ x → x < a+n → f x=g x := by
  simp only [slice,List.map_eq_map_iff,List.mem_range'_1,and_imp]

theorem carry_prefix (p t : Row) (fs : Row → List Row) :
    carry p.length fs (p++t) = (fs t).map (p++·) := by
  induction p with
  | nil => simp [carry]
  | cons h p ih => simp [carry,ih,List.map_map,Function.comp_def]

theorem mem_carried {p q x y : Row} (eq : p.length=q.length) (fs : Row → List Row) :
    p++x ∈ carry q.length fs (q++y) ↔ p=q ∧ x∈fs y := by
  rw [carry_prefix]
  constructor
  · rintro h
    obtain ⟨z,hz,append⟩ := List.mem_map.mp h
    exact ⟨List.append_inj_left append.symm eq,
      (List.append_inj_right append.symm eq) ▸ hz⟩
  · rintro ⟨rfl,h⟩
    exact List.mem_map.mpr ⟨_,h,rfl⟩

theorem switch_tail (m : Bool) (x t : Row) (len : x.length=5) :
    switchRows m (x++t) = (switchRows m x).map (· ++ t) := by
  match x with
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] => simp at len
  | a::b::c::d::e::more =>
    have emp : more=[] := by simpa only [List.length_cons, Nat.succ.injEq,
      List.length_eq_zero_iff] using len
    subst more
    cases m
    · by_cases eq : a=b ∧ c=d <;> simp [switchRows,eq]
    · by_cases eq : b=c ∧ d=e <;> simp [switchRows,eq]

theorem switch_memory {top bottom x y : Row} (m : Bool)
    (nt : top.length=5) (nb : bottom.length=5) :
    top++x ∈ switchRows m (bottom++y) ↔ top ∈ switchRows m bottom ∧ x=y := by
  rw [switch_tail m _ _ nb]
  constructor
  · intro h
    obtain ⟨row,ok,eq⟩ := List.mem_map.mp h
    have len : row.length=top.length := by
      exact (previous_length (g:=.switch 0) (m:=m) ok).trans (nb.trans nt.symm)
    exact ⟨List.append_inj_left eq len ▸ ok,(List.append_inj_right eq len).symm⟩
  · rintro ⟨ok,rfl⟩; exact List.mem_map.mpr ⟨_,ok,rfl⟩

def pinColor (u v : Row) (i : Cell) : Bool :=
  (if i.val<5 then u else v)[col i]?.getD false

private theorem localFive (m : Bool) (top bot : Fin 32) :
    fiveColors top ∈ switchRows m (fiveColors bot) ↔
    ∀ i ∈ entryPorts m, pinColor (fiveColors top) (fiveColors bot) i =
      pinColor (fiveColors top) (fiveColors bot) (gateExit m i) := by
  revert m top bot
  set_option maxRecDepth 20000 in
  set_option maxHeartbeats 0 in decide

private theorem five_code (x : Row) (len : x.length=5) : ∃ t : Fin 32, fiveColors t=x := by
  have all : ∀ (a b c d e : Bool),
      [a,b,c,d,e] ∈ (List.finRange 32).map fiveColors := by decide
  match x with
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] => simp at len
  | a::b::c::d::e::more =>
    have emp : more=[] := by simpa only [List.length_cons, Nat.succ.injEq,
      List.length_eq_zero_iff] using len
    subst more
    obtain ⟨t,_,eq⟩ := List.mem_map.mp (all a b c d e)
    exact ⟨t,eq⟩

theorem switch_pairs (m : Bool) (u v : Row) (hu : u.length=5) (hv : v.length=5) :
    u ∈ switchRows m v ↔ ∀ i ∈ entryPorts m, pinColor u v i = pinColor u v (gateExit m i) := by
  obtain ⟨top,rfl⟩ := five_code _ hu
  obtain ⟨bottom,rfl⟩ := five_code _ hv
  exact localFive _ _ _

theorem agrees_append (c : Port → Bool) (u v : List Wire) :
    Agrees c (u++v) ↔ Agrees c u ∧ Agrees c v := by
  simp [Agrees,List.mem_append,or_imp,forall_and]

theorem agrees_through (c : Port → Bool) (start h : Nat) (xs : List Nat) :
    Agrees c (xs.map (through start h)) ↔ ∀ x ∈ xs, c (.seam start x) = c (.seam (start+h) x) := by
  simp [Agrees,through]

theorem cut_at (f : Nat → Bool) {w a n : Nat} (fit : a+n ≤ w) :
    slice f 0 w = slice f 0 a ++ (slice f a n ++ slice f (a+n) (w-(a+n))) := by
  rw [show w = a+(n+(w-(a+n))) by omega] at ⊢
  rw [slice_split f 0 a, Nat.zero_add, slice_split f a n]
  congr 3
  omega

theorem pin_lookup (c : Port → Bool) (y a : Nat) (i : Cell) :
    pinColor (slice (fun x => c (.seam y x)) a 5)
      (slice (fun x => c (.seam (y+20) x)) a 5) i = c (switchPort y a i) := by
  have hc : col i < 5 := Nat.lt_succ_of_le (switch_bounds.2 i)
  unfold pinColor switchPort
  split <;> simp [slice,List.getElem?_eq_getElem, hc,List.getElem?_map, List.getElem?_range', *]

end DiceReduction.Network
