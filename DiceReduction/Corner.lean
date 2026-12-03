import DiceReduction.FormulaBoardNPComplete

namespace DiceReduction
open Encoding

/-- Start in the corner, choosing any rotation of the given die. -/
def cornerLanguage (p : InitialFaces) (x : Bits) : Prop :=
  ∃ b, readBoard x = some b ∧ ∃ q tail, MarkedRoute p b (⟨(0,0),q⟩ :: tail)

namespace BoardStack
open Cook Cook.Tape Cook.Tape.Stacks Cmd

def solveCorner (p : InitialFaces) : Cmd Unit :=
  .bind loadBoard fun _ => .bind choosePose fun q => .loop (walkBody p) q

theorem cornerSound (p : InitialFaces) (std : p.standard) (x : Bits)
    (h : Eval (solveCorner p) (Store.initial x) t () last) : cornerLanguage p x := by
  obtain ⟨_,_,_,_,_,load,rest⟩ := unbind h
  obtain ⟨L,hx,rfl⟩ := load_sound x load
  obtain ⟨_,_,q,mid,_,guess,walk⟩ := unbind rest
  have eq := (choose_sound (List.finRange 24) guess).2
  subst mid
  obtain ⟨tail,len,seg⟩ := walking_sound p (world_initial L) walk
  have start : current L.board L.ready q = ⟨(0,0),q⟩ := by simp [current,atIndex,index,Layout.ready]
  refine ⟨L.board,hx ▸ readBoard_input _,q,tail,?_⟩
  rw [←start]
  apply (marked_iff_segment p std ..).mpr
  exact ⟨len.trans (world_digits L).symm,seg⟩

theorem cornerComplete (p : InitialFaces) (std : p.standard) (x : Bits) (h : cornerLanguage p x) :
    ∃ t ≤ solveClock x.length, ∃ last, Eval (solveCorner p) (Store.initial x) t () last := by
  obtain ⟨b,read,q,vs,route⟩ := h
  obtain ⟨L,rfl⟩ := every_board b
  rw [readBoard_sound read]
  obtain ⟨j,hj,load⟩ := load_good L
  obtain ⟨len,seg⟩ := (marked_iff_segment p std ..).mp route
  let n := (input L.board).length
  have digits : L.board.digits.length≤n := (input_bounds _).1
  have dims := (input_bounds L.board).2
  have wBound : L.width≤n := by change L.grid.length+L.width≤n at dims; omega
  have wr : roundBound L≤9*n+75 := by unfold roundBound; omega
  have bound := Nat.mul_le_mul (Nat.le_trans (Nat.le_of_eq len) digits) wr
  obtain ⟨a,ha,pick⟩ := choose_complete (List.finRange 24) (Cook.fin_listed q) L.ready
  obtain ⟨t,ht,last,walk⟩ := walking_complete p ⟨(0,0),q⟩ vs (world_initial L)
    (by simp [index,Layout.ready,linear]) (len.trans (world_digits L)) seg
  refine ⟨t+a+j,?_,last,Eval.bind load.eval (Eval.bind pick walk)⟩
  simp at ha
  change t+a+j≤loadClock n+5*n+50+n*(9*n+75)
  change j≤loadClock n at hj
  omega

noncomputable def cornerRecognizer (p : InitialFaces) (std : p.standard) : NPRecognizer (cornerLanguage p) := by
  apply Routine.recognizer (Listed.listing (α:=Symbol)) (solveCorner p).compile 0 Symbol.bit stackClock
  · intro x yes
    obtain ⟨t,ht,final,run⟩ := cornerComplete p std x yes
    refine ⟨t,ht,final.contents,?_⟩
    rw [Store.initial_tape]
    exact Cmd.complete run
  · intro x t final run
    rw [Store.initial_tape] at run
    obtain ⟨s,h,_⟩ := Cmd.sound (solveCorner p) (Store.initial x) run
    exact cornerSound p std x h

end BoardStack

namespace Plesnik.Layout
open Cook Cook.Complexity

theorem corner_npComplete (p : InitialFaces) (std : p.standard) : NPComplete (cornerLanguage p) := by
  refine ⟨⟨BoardStack.cornerRecognizer p std⟩,?_⟩
  intro L r
  refine ⟨manyOne_of_tableau r (Bit.recognizerTableauTransduction r) (markingBits p ∘ compileFormula)
    ((markingTransduction p).comp compileFormulaMachine) ?_⟩
  intro F
  obtain ⟨b,_,printed,_,models⟩ := formulaBoard_correct F.2
  simp only [Function.comp_apply,compileFormula_encode,printed,markingBits_input p std]
  constructor
  · rintro ⟨b',read,q,tail,route⟩
    exact (models p std false).mp ⟨b',read,_,rfl,route⟩
  · intro yes
    obtain ⟨b',read,tail,route⟩ := (Verifier.fixed_language p _).mp ((models p std true).mpr yes)
    exact ⟨b',read,0,tail,route⟩

end Plesnik.Layout
end DiceReduction
