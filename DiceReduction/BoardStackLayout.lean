import DiceReduction.BoardStackGrid

namespace DiceReduction.BoardStack
open Encoding

structure Layout where
  width : Nat
  grid : List (List Digit)
  width_pos : 0<width
  height_pos : 0<grid.length
  rows : ∀ xs∈grid, xs.length=width
  positive : ∀ d∈grid.flatten, 0<d.val

theorem flat_length {A} (g : List (List A)) (h : ∀ x∈g, x.length=w) :
    g.flatten.length=g.length*w := by
  induction g with
  | nil => simp
  | cons x g ih =>
    have wh := h x List.mem_cons_self
    have tail := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp [wh,tail,Nat.succ_mul,Nat.add_comm]

def Layout.board (L : Layout) : Board where
  width := L.width
  height := L.grid.length
  digits := labels L.grid.flatten
  width_pos := L.width_pos
  height_pos := L.height_pos
  size_eq := by simpa only [labels,List.length_map] using flat_length _ L.rows
  valid d hd := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hd
    exact ⟨L.positive _ ha,by have := a.isLt; omega⟩

def Layout.ready (L : Layout) : Store :=
  {width:=L.width,right:=tableCells L.grid,remaining:=L.grid.flatten.length}

private def chunks {A} (w : Nat) : Nat → List A → List (List A)
  | 0,_ => []
  | h+1,xs => xs.take w :: chunks w h (xs.drop w)

private theorem chunk_spec {A} (xs : List A) (w h : Nat) (size : xs.length=h*w) :
    (chunks w h xs).length=h ∧ (∀ row∈chunks w h xs,row.length=w) ∧ (chunks w h xs).flatten=xs := by
  induction h generalizing xs with
  | zero => simp [chunks] at *; exact size
  | succ h ih =>
    rw [Nat.succ_mul] at size
    have rem : (xs.drop w).length=h*w := by simp; omega
    obtain ⟨len,all,flat⟩ := ih _ rem
    simp [chunks,len,flat,List.length_take,Nat.min_eq_left (show w≤xs.length by omega)]
    exact all

theorem every_board (b : Board) : ∃ L : Layout, L.board=b := by
  let ds := b.digits.map (fun i => (⟨i%7,Nat.mod_lt _ (by decide)⟩ : Digit))
  have values : labels ds=b.digits := by
    simp only [ds,labels,List.map_map]
    have eq := List.map_congr_left (l:=b.digits) (f:=fun i => i%7) (g:=id) (fun d hd =>
      Nat.mod_eq_of_lt (by have := (b.valid _ hd).2; omega))
    simpa using eq
  have dims : ds.length=b.height*b.width := by simp [ds,b.size_eq]
  obtain ⟨h,rows,flat⟩ := chunk_spec ds b.width b.height dims
  let L : Layout := ⟨b.width,chunks b.width b.height ds,b.width_pos,by rw [h]; exact b.height_pos,rows,by
    rw [flat]
    intro d hd
    apply (b.valid d.val _).1
    rw [←values]
    exact List.mem_map.mpr ⟨d,hd,rfl⟩⟩
  refine ⟨L,?_⟩
  cases b
  simp_all [Layout.board,L]

@[simp] theorem cells_len (first : Bool) (ds : List Digit) : (cells first ds).length=ds.length := by
  induction ds generalizing first with
  | nil => rfl
  | cons a ds ih => simp [cells,ih]

@[simp] theorem tableCells_len (g : List (List Digit)) : (tableCells g).length=g.flatten.length := by
  induction g with
  | nil => rfl
  | cons row rs ih => simp [tableCells] at *

end DiceReduction.BoardStack
