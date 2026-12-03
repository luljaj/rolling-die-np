import DiceReduction.LowerMachine

namespace DiceReduction.Printer
open Strip Verifier Encoding

inductive PackState
  | count (left reverse : List Nat) (size : Nat)
  | field (left : List Nat) (height : Nat) (out : Bits)
  | ones (left : List Nat) (height n : Nat) (out : Bits)
  | width (height n : Nat) (out : Bits)
  | height (n : Nat) (out : Bits)

def packStep (w : Nat) : Transition PackState Bits
  | .count [] rev size => .inr (.field rev (size/w) [])
  | .count (d::ds) rev size => .inr (.count ds (d::rev) (size+1))
  | .field [] h out => .inr (.width h w (false::out))
  | .field (d::ds) h out => .inr (.ones ds h d (false::out))
  | .ones ds h 0 out => .inr (.field ds h out)
  | .ones ds h (n+1) out => .inr (.ones ds h n (true::out))
  | .width h 0 out => .inr (.height h (false::out))
  | .width h (n+1) out => .inr (.width h n (true::out))
  | .height 0 out => .inl out
  | .height (n+1) out => .inr (.height n (true::out))

private theorem tabs (n : Nat) (b : Bool) (out : Bits) :
    List.replicate (n+1) b ++ out=List.replicate n b ++ b::out := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [List.replicate_succ,List.cons_append,List.cons.injEq,true_and] using ih

private theorem pack_height (w h : Nat) (out : Bits) :
    Executes (packStep w) (.height h out) (h+1) (List.replicate h true++out) := by
  induction h generalizing out with
  | zero => exact .done rfl
  | succ h ih => rw [tabs]; exact .more rfl (ih _)

private theorem pack_width (w h n : Nat) (out : Bits) :
    Executes (packStep w) (.width h n out) (h+1+n+1)
      (unary h++List.replicate n true++out) := by
  induction n generalizing out with
  | zero => simpa [unary,List.append_assoc] using
      (Executes.more (step:=packStep w) (s:=.width h 0 out) rfl (pack_height w h (false::out)))
  | succ n ih =>
    simpa [List.append_assoc,tabs] using
      (Executes.more (step:=packStep w) (s:=.width h (n+1) out) rfl (ih (true::out)))

private theorem pack_ones (w h n : Nat) (ds : List Nat) (out : Bits) {t target}
    (next : Executes (packStep w) (.field ds h (List.replicate n true++out)) t target) :
    Executes (packStep w) (.ones ds h n out) (t+n+1) target := by
  induction n generalizing out with
  | zero => exact .more rfl next
  | succ n ih =>
    rw [tabs] at next
    exact .more rfl (ih _ next)

private theorem pack_fields (w h : Nat) (ds : List Nat) (out : Bits)
    (valid : ∀ d ∈ ds, d≤6) :
    ∃ t ≤ 8*ds.length+w+h+3, Executes (packStep w) (.field ds h out) t
      (unary h++unary w++numbers ds.reverse++out) := by
  induction ds generalizing out with
  | nil =>
    have step := Executes.more (step:=packStep w) (s:=.field [] h out) rfl
      (pack_width w h w (false::out))
    exact ⟨h+1+w+1+1,by simp; omega,
      by simpa [unary,numbers,List.append_assoc] using step⟩
  | cons d ds ih =>
    obtain ⟨t,bound,ok⟩ := ih (unary d++out) (fun v hv => valid v (by simp [hv]))
    have next := pack_ones w h d ds (false::out) (by simpa [unary,List.append_assoc] using ok)
    have step := Executes.more (step:=packStep w) (s:=.field (d::ds) h out) rfl next
    exact ⟨t+d+1+1,by have := valid d (by simp); simp [Nat.mul_succ]; omega,
      by simpa [numbers,List.append_assoc,unary] using step⟩

private theorem pack_count (w : Nat) (left rev : List Nat) (size : Nat) {t target}
    (done : Executes (packStep w) (.field (left.reverse++rev) ((size+left.length)/w) []) t target) :
    Executes (packStep w) (.count left rev size) (t+left.length+1) target := by
  induction left generalizing rev size with
  | nil => exact .more rfl (by simpa using done)
  | cons d ds ih =>
    apply Executes.more (step:=packStep w) (s:=.count (d::ds) rev size) rfl
    apply ih
    simpa [List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using done

theorem pack_board (b : Board) :
    ∃ t ≤ 9*b.digits.length+b.width+b.height+4, Executes (packStep b.width)
      (.count b.digits [] 0) t (input b) := by
  obtain ⟨t,ht,ok⟩ := pack_fields b.width b.height b.digits.reverse []
    (fun d hd => (b.valid d (List.mem_reverse.mp hd)).2)
  have len : b.digits.length/b.width=b.height := by simp [b.size_eq,b.width_pos]
  have run := pack_count b.width b.digits [] 0 (t:=t) (target:=input b) (by
    simpa [input,len,List.append_assoc] using ok)
  exact ⟨_,by simp at ht; omega,run⟩

end DiceReduction.Printer
