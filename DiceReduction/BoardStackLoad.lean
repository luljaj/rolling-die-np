import DiceReduction.BoardStackLayout

namespace DiceReduction.BoardStack
open Cook.Tape.Stacks Cmd Encoding

private def headerStore (h w : Nat) (bits : Bits) : Store := {height:=h,width:=w,raw:=bits}

private theorem reverse_initial (x : Bits) :
    Delivers (transfer rawInput stream) (Store.initial x) (3*x.length+2) () {raw:=x} := by
  simpa [rawInput,stream,Store.initial] using transfer_run rawInput stream (by decide) (Store.initial x)

private theorem end_input (s : Store) (empty : s.raw=[]) : Delivers finishedInput s 2 () s := by
  have same := stream.write_vals s
  have shape : stream.vals s=[] := empty
  rw [shape] at same
  unfold finishedInput
  apply Delivers.bind (u:=1) (v:=1) (by simpa [shape,same] using popD stream s)
  exact retD _ _

private theorem bad_end (s : Store) (non : s.raw≠[]) : Rejects finishedInput s := by
  cases e : s.raw with
  | nil => contradiction
  | cons a xs =>
    have eq : stream.vals s=a::xs := e
    unfold finishedInput
    apply Delivers.bindR (by simpa [eq] using popD stream s)
    exact failR _

private theorem finish_layout (L : Layout) :
    Delivers (transfer before after) (tableEnd (headerStore L.grid.length L.width
      (numbers (labels L.grid.flatten))) L.grid []) (3*L.grid.flatten.length+2) () L.ready := by
  simpa [tableEnd,headerStore,before,after,Layout.ready] using transfer_run before after (by decide)
    (tableEnd (headerStore L.grid.length L.width (numbers (labels L.grid.flatten))) L.grid [])

def loadClock (n : Nat) := (n+1)*(40*n+60)+20

theorem load_good (L : Layout) : ∃ t ≤ loadClock (input L.board).length,
    Delivers loadBoard (Store.initial (input L.board)) t () L.ready := by
  let h := L.grid.length
  let w := L.width
  let body := numbers (labels L.grid.flatten)
  let x := input L.board
  let afterH : Store := {height:=h,raw:=unary w++body}
  let afterW := headerStore h w body
  have eq : x = unary h++(unary w++body) := by simp [x,input,Layout.board,h,w,body,List.append_assoc]
  have header1 : Delivers (readCount rows) {raw:=x} (4*h+3) () afterH :=
    readCount_rows {raw:=x} h _ eq
  have header2 : Delivers (readCount columns) afterH (4*w+3) () afterW :=
    readCount_columns afterH w body rfl
  have rowsOK : rows.vals afterH ≠ [] := by
    intro e
    have len := congrArg List.length e
    simp only [rows,afterH,List.length_replicate,List.length_nil] at len
    exact (Nat.ne_of_gt L.height_pos) len
  have colsOK : columns.vals afterW ≠ [] := by simp [columns,afterW,headerStore,w]; have := L.width_pos; omega
  obtain ⟨u,hu,rowPos⟩ := nonempty_good rows afterH rowsOK
  obtain ⟨v,hv,colPos⟩ := nonempty_good columns afterW colsOK
  obtain ⟨j,hj,all⟩ := grid_good afterW L.grid [] rfl rfl L.rows L.positive (by simp [afterW,headerStore,body])
  let prepped := tableEnd afterW L.grid []
  have ending := end_input prepped rfl
  have fin := finish_layout L
  have make : Delivers loadBoard (Store.initial x)
      ((3*L.grid.flatten.length+2+2+j+v+(4*w+3)+u+(4*h+3))+(3*x.length+2)) () L.ready := by
    unfold loadBoard
    apply Delivers.bind (v:=_) (reverse_initial x)
    apply Delivers.bind (v:=_) header1
    apply Delivers.bind (v:=_) rowPos
    apply Delivers.bind (v:=_) header2
    apply Delivers.bind (v:=_) colPos
    apply Delivers.bind (v:=_) all
    exact Delivers.bind (f:=fun _ => transfer before after) ending fin
  refine ⟨_,?_,make⟩
  let n := x.length
  have sizes := input_bounds L.board
  change L.board.digits.length ≤ n ∧ h+w≤n at sizes
  have cells : L.grid.flatten.length ≤ n := by simpa only [Layout.board,labels,List.length_map] using sizes.1
  have fwh := Nat.mul_le_mul (show h≤n+1 by omega)
    (show rowClock w≤40*n+60 by unfold rowClock; omega)
  change j ≤ h*rowClock w+2 at hj
  change _ ≤ (n+1)*(40*n+60)+20
  have wh := Nat.mul_le_mul (show h≤n by omega) (show rowClock w ≤ 40*n+10 by unfold rowClock; omega)
  have eq1 : (n+1)*(40*n+60) = n*(40*n+10)+50*n+(40*n+60) := by
    rw [Nat.succ_mul,show 40*n+60=(40*n+10)+50 by omega,Nat.mul_add,Nat.mul_comm n 50]
  change 3*L.grid.flatten.length+2+2+j+v+(4*w+3)+u+(4*h+3)+(3*n+2) ≤ _
  omega

private theorem count_shape {f : Field Unit} (diff : stream.reg≠f.reg) (s : Store)
    (h : Eval (readCount f) s t () z) : ∃ n tail, s.raw=unary n++tail := by
  cases e : readUnary s.raw with
  | none => exact False.elim (readCount_bad f diff s e h)
  | some p => obtain ⟨n,tail⟩ := p; exact ⟨n,tail,readUnary_sound e⟩

theorem load_sound (x : Bits) (run : Eval loadBoard (Store.initial x) t () final) :
    ∃ L : Layout, x=input L.board ∧ final=L.ready := by
  obtain ⟨_,_,rest⟩ := (reverse_initial x).after run
  obtain ⟨_,_,_,_,_,first,afterH⟩ := unbind rest
  ·
    obtain ⟨h,tail,head⟩ := count_shape (f:=rows) (by decide) _ first
    let sH : Store := {height:=h,raw:=tail}
    have atH : Delivers (readCount rows) {raw:=x} (4*h+3) () sH := readCount_rows {raw:=x} h tail head
    obtain ⟨_,rfl,rfl⟩ := atH.unique first
    have pos : 0<h := by
      by_cases hz : h=0
      · obtain ⟨_,_,_,_,_,yes,_⟩ := unbind afterH
        exact False.elim (nonempty_bad rows sH (by simp [rows,sH,hz]) yes)
      · omega
    obtain ⟨_,_,pr⟩ := nonempty_good rows sH (by simp [rows,sH]; omega)
    obtain ⟨_,_,rest⟩ := pr.after afterH
    obtain ⟨_,_,_,_,_,second,afterW⟩ := unbind rest
    ·
      obtain ⟨w,body,width⟩ := count_shape (f:=columns) (by decide) _ second
      let sW := headerStore h w body
      have atW : Delivers (readCount columns) sH (4*w+3) () sW := readCount_columns sH w body width
      obtain ⟨_,rfl,rfl⟩ := atW.unique second
      have wp : 0<w := by
        by_cases we : w=0
        · obtain ⟨_,_,_,_,_,yes,_⟩ := unbind afterW
          exact False.elim (nonempty_bad columns sW (by simp [sW,headerStore,columns,we]) yes)
        · omega
      obtain ⟨_,_,ok⟩ := nonempty_good columns sW (by simp [columns,sW,headerStore]; omega)
      obtain ⟨_,_,rest⟩ := ok.after afterW
      obtain ⟨_,_,_,_,_,parsed,afterGrid⟩ := unbind rest
      ·
        rcases grid_total sW rfl with success | bad
        · obtain ⟨g,trailing,gh,gw,positive,shape,_,_,del⟩ := success
          obtain ⟨_,rfl,rfl⟩ := del.unique parsed
          have endBits : trailing=[] := by
            by_cases e : trailing=[]
            · exact e
            · obtain ⟨_,_,_,_,_,yes,_⟩ := unbind afterGrid
              exact False.elim (bad_end _ e yes)
          subst trailing
          obtain ⟨_,_,ending⟩ := (end_input (tableEnd sW g []) rfl).after afterGrid
          let L : Layout := ⟨w,g,wp,by change g.length=h at gh; omega,gw,positive⟩
          have bodyEq : body=numbers (labels g.flatten) := by simpa [sW,headerStore] using shape
          have gh' : g.length=h := gh
          have atLast : Delivers (transfer before after) (tableEnd sW g []) (3*g.flatten.length+2) () L.ready := by
            simpa [L,sW,bodyEq,gh'] using finish_layout L
          have finalEq := (atLast.unique ending).2.2
          refine ⟨L,?_,finalEq⟩
          change x=unary h++tail at head
          change tail=unary w++body at width
          simp [head,width,bodyEq,input,L,Layout.board,gh',List.append_assoc]
        · exact False.elim (bad parsed)

end DiceReduction.BoardStack
