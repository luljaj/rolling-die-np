import DiceReduction.CookBitEncoding

namespace DiceReduction.Cook.Bit.TableauStage

set_option linter.constructorNameAsVariable false

open Complexity (Bits)
open Encoding (unary)

/-- The closed tableau program uses four nested index registers. -/
inductive Ref | zero | time | width | t | h | j | u | v deriving DecidableEq, Repr
abbrev Env := Ref → Nat

inductive Stream where
  | bits (xs : Bits)
  | cat (p q : Stream)
  | each (bound idx : Ref) (body : Stream)
  | ne (a b : Ref) (body : Stream)
  | input (j : Ref) (blank zero one : Stream)

def set (v : Env) (i : Ref) (n : Nat) : Env := fun j => if j=i then n else v j

def Stream.eval (x : Bits) (v : Env) : Stream → Bits
  | .bits bs => bs
  | .cat p q => p.eval x v ++ q.eval x v
  | .each r i p => (List.finRange (v r)).flatMap fun j => p.eval x (set v i j.val)
  | .ne a b p => if v a = v b then [] else p.eval x v
  | .input i blank zero one =>
    match x[v i]? with
    | none => blank.eval x v
    | some false => zero.eval x v
    | some true => one.eval x v

def fixed (xs : List A) (p : A → Stream) : Stream :=
  xs.foldr (fun a tail => (p a).cat tail) (.bits [])

@[simp] theorem eval_fixed (xs : List A) (p : A → Stream) (x : Bits) (v : Env) :
    (fixed xs p).eval x v = xs.flatMap (fun a => (p a).eval x v) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simpa [fixed, Stream.eval] using congrArg ((p a).eval x v ++ ·) ih

/-- The inner unary multiplication loop uses a private index distinct from the
    row and column registers. -/
def ones (r : Ref) : Stream := .each r .v (.bits [true])
def const (n : Nat) : Stream := .bits (List.replicate n true)
def plus1 (p : Stream) : Stream := p.cat (.bits [true])
def predOnes (r : Ref) : Stream := .each r .v (.ne .v .zero (.bits [true]))

private theorem flatMap_const (xs : List A) (ys : List B) :
    (xs.flatMap fun _ => ys) = (List.replicate xs.length ys).flatten := by
  induction xs <;> simp_all [List.replicate_succ]
private theorem rep_add (n m : Nat) : List.replicate (n+m) true = List.replicate n true ++ List.replicate m true := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_add, List.replicate_succ, ih, List.replicate_succ, List.cons_append]

private theorem rep_times (n m : Nat) :
    (List.replicate n (List.replicate m true)).flatten = List.replicate (n*m) true := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, ih, Nat.succ_mul, Nat.add_comm (n*m), rep_add]

@[simp] theorem eval_ones (r : Ref) (x : Bits) (v : Env) :
    (ones r).eval x v = List.replicate (v r) true := by
  simp [ones, Stream.eval, flatMap_const, ← List.replicate_one, rep_times]

private theorem skip_zero (xs : List (Fin n)) (hn : ∀ j ∈ xs, j.val ≠ 0) :
    (xs.flatMap (fun j => if j.val = 0 then [] else [true])) = List.replicate xs.length true := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp [hn a (by simp), ih (fun j hj => hn j (by simp [hj])), List.replicate_succ]

@[simp] theorem eval_pred (r : Ref) (x : Bits) (v : Env) (hz : v .zero = 0) :
    (predOnes r).eval x v = List.replicate (v r - 1) true := by
  simp only [predOnes, Stream.eval, set, if_pos rfl]
  change (List.flatMap (fun j : Fin (v r) => if j.val = v .zero then [] else [true]) _) = _
  rw [hz]
  generalize v r = n
  cases n with
  | zero => rfl
  | succ n =>
    rw [List.finRange_succ, List.flatMap_cons]
    simp only [Fin.val_zero, if_true, List.nil_append, Nat.add_sub_cancel]
    rw [skip_zero]
    · simp
    · intro j hj
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hj
      simp

def slice (q a : Nat) : Stream :=
  (const (q+3)).cat (.each .width .v (const (a+1)))

def timesSlice (q a : Nat) (t : Ref) : Stream := .each t .u (slice q a)

def stateId (q a : Nat) (t : Ref) (next : Bool) (s : Fin q) : Stream :=
  ((timesSlice q a t).cat (if next then slice q a else .bits [])).cat (const s.val)

def headId (q a : Nat) (t : Ref) (next : Bool) (h : Stream) : Stream :=
  (((timesSlice q a t).cat (if next then slice q a else .bits [])).cat (const (q+2))).cat h

def tapeId (q a : Nat) (t : Ref) (next : Bool) (j : Ref) (d : Fin a) : Stream :=
  (((((timesSlice q a t).cat (if next then slice q a else .bits [])).cat (const (q+3))).cat
    (ones .width)).cat (.each j .v (const a))).cat (const d.val)

def choiceId (q a : Nat) (t : Ref) (b : Fin 2) : Stream :=
  (timesSlice q a t).cat (const (q+b.val))

def movePos (h : Ref) : Motion → Stream
  | .left => predOnes h
  | .stay => ones h
  | .right => plus1 (ones h)

def header (q a : Nat) : Stream := (Stream.each .width .u (slice q a)).cat (.bits [false])

def lit (p : Stream) (sign : Bool) : Stream := ((Stream.bits [true]).cat p).cat (.bits [false, sign])
def clause (p : Stream) : Stream := ((Stream.bits [true]).cat p).cat (.bits [false])
def assert (p : Stream) := clause (lit p true)
def implies (prem : List Stream) (p : Stream) :=
  clause ((lit p true).cat (fixed prem (lit · false)))

def fixedChoice (n : Nat) (name : Fin n → Stream) : Stream :=
  (clause (fixed (List.finRange n) (fun i => lit (name i) true))).cat
    (fixed (List.finRange n) fun i => fixed (List.finRange n) fun j =>
      if i = j then .bits [] else clause ((lit (name i) false).cat (lit (name j) false)))

def headChoice (q a : Nat) : Stream :=
  (clause (.each .width .h (lit (headId q a .t false (ones .h)) true))).cat
    (.each .width .h (.each .width .j (.ne .h .j
      (clause ((lit (headId q a .t false (ones .h)) false).cat
        (lit (headId q a .t false (ones .j)) false))))))

def initial (M : Turing q a) : Stream :=
  ((assert (stateId q a .zero false M.initial)).cat
    (assert (headId q a .zero false (const 0)))).cat
    (.each .width .j (.input .j
      (assert (tapeId q a .zero false .j M.blank))
      (assert (tapeId q a .zero false .j (M.inputSymbol false)))
      (assert (tapeId q a .zero false .j (M.inputSymbol true)))))

def row (q a : Nat) : Stream :=
  ((fixedChoice q (stateId q a .t false)).cat (headChoice q a)).cat
    (.each .width .j (fixedChoice a (tapeId q a .t false .j)))

def effect (M : Turing q a) (s : Fin q) (d : Fin a) (b : Fin 2) : Stream :=
  let (s', d', mv) := M.transition s d (decodeBit b)
  let pre := [headId q a .t false (ones .h), stateId q a .t false s,
    tapeId q a .t false .h d, choiceId q a .t b]
  ((implies pre (stateId q a .t true s')).cat
    (implies pre (headId q a .t true (movePos .h mv)))).cat
    (implies pre (tapeId q a .t true .h d'))

def step (M : Turing q a) : Stream :=
  ((fixedChoice 2 (choiceId q a .t)).cat
    (.each .width .h (fixed (List.finRange q) fun s =>
      fixed (List.finRange a) fun d => fixed (List.finRange 2) fun b => effect M s d b))).cat
    (.each .width .h (.each .width .j (.ne .j .h
      (fixed (List.finRange a) fun d => implies
        [headId q a .t false (ones .h), tapeId q a .t false .j d]
        (tapeId q a .t true .j d)))))

def accepting (M : Turing q a) : Stream :=
  clause (.each .width .t (fixed ((List.finRange q).filter M.accept) fun s =>
    lit (stateId q a .t false s) true))

def program (M : Turing q a) : Stream :=
  (((((header q a).cat (initial M)).cat (.each .width .t (row q a))).cat
    (.each .time .t (step M))).cat (accepting M)).cat (.bits [false])

def initialEnv (T : Nat) : Env
  | .time => T
  | .width => T+1
  | _ => 0


private theorem rep_join (m n : Nat) :
    List.replicate m true ++ List.replicate n true = List.replicate (m+n) true := (rep_add ..).symm

@[simp] theorem eval_slice (q a : Nat) (x : Bits) (v : Env) :
    (slice q a).eval x v = List.replicate (sliceWidth q a (v .width)) true := by
  simp [slice, const, Stream.eval, flatMap_const, rep_times, sliceWidth, rep_join, Nat.mul_comm]

@[simp] theorem eval_timesSlice (q a : Nat) (t : Ref) (x : Bits) (v : Env) :
    (timesSlice q a t).eval x v = List.replicate (v t * sliceWidth q a (v .width)) true := by
  simp [timesSlice, Stream.eval, set, flatMap_const, rep_times]

private def tick (v : Env) (t : Ref) (next : Bool) := if next then v t + 1 else v t

private theorem eval_state (q a : Nat) (t : Ref) (next : Bool) (s : Fin q) (x : Bits) (v : Env) :
    (stateId q a t next s).eval x v =
    List.replicate (atomId q a (v .width) (.state (tick v t next) s)) true := by
  cases next <;> simp [stateId, Stream.eval, tick, const, atomId, Nat.succ_mul, rep_join]

private theorem eval_head (q a : Nat) (t : Ref) (next : Bool) (p : Stream) (h : Nat) (x : Bits) (v : Env)
    (hp : p.eval x v = List.replicate h true) :
    (headId q a t next p).eval x v =
    List.replicate (atomId q a (v .width) (.head (tick v t next) h)) true := by
  cases next <;> simp [headId, Stream.eval, tick, const, atomId, Nat.succ_mul, rep_join, hp, Nat.add_assoc]

private theorem eval_tape (q a : Nat) (t : Ref) (next : Bool) (j : Ref) (d : Fin a) (x : Bits) (v : Env) :
    (tapeId q a t next j d).eval x v =
    List.replicate (atomId q a (v .width) (.tape (tick v t next) (v j) d)) true := by
  cases next <;> simp [tapeId, Stream.eval, tick, const, atomId, Nat.succ_mul, rep_join, flatMap_const,
    rep_times, Nat.add_assoc]

private theorem eval_choice (q a : Nat) (t : Ref) (b : Fin 2) (x : Bits) (v : Env) :
    (choiceId q a t b).eval x v =
    List.replicate (atomId q a (v .width) (.choice (v t) b)) true := by
  simp [choiceId, Stream.eval, const, atomId, rep_join, Nat.add_assoc]

private theorem eval_move (h : Ref) (x : Bits) (v : Env) (hz : v .zero=0) (mv : Motion) :
    (movePos h mv).eval x v = List.replicate (mv.move (v h)) true := by
  cases mv <;> simp [movePos, plus1, Stream.eval, hz, Motion.move]
  exact rep_join _ 1

private def rawLit (w : Nat) (l : Lit (Atom q a)) : Bits :=
  true :: unary (atomId q a w l.1) ++ [l.2]
private def rawClause (w : Nat) (c : List (Lit (Atom q a))) : Bits :=
  true :: c.flatMap (rawLit w) ++ [false]
private def raw (w : Nat) (F : CNF (Atom q a)) := F.flatMap (rawClause w)

private theorem flat_congr {xs : List A} {f g : A → List B} (h : ∀ a ∈ xs, f a = g a) :
    xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [h a (by simp), ih (fun j hj => h j (by simp [hj]))]

private theorem raw_map (w : Nat) (hw : 0<w) (F : CNF (Atom q a)) (ok : AllValid w F) :
    encodeClauses (mapCNF (atomFin q a w hw) F) = raw w F := by
  unfold encodeClauses mapCNF raw
  rw [List.flatMap_map]
  apply flat_congr
  intro c hc
  unfold encodeClause encodeLits rawClause
  rw [List.flatMap_map]
  congr 2
  apply flat_congr
  intro l hl
  simp [rawLit, encodeLit, withSign, atomFin_val hw (ok c hc l hl), Function.comp_def]

@[simp] private theorem raw_append (w : Nat) (F G : CNF (Atom q a)) :
    raw w (F++G) = raw w F ++ raw w G := by simp [raw, List.flatMap_append]

@[simp] private theorem raw_every (w n : Nat) (f : Fin n → CNF (Atom q a)) :
    raw w (every n f) = (List.finRange n).flatMap fun i => raw w (f i) := by
  simp [raw, every, List.flatMap_assoc]

private theorem eval_lit (w : Nat) (a' : Atom q a) (p : Stream) (sign : Bool) {x : Bits} {v : Env}
    (hp : p.eval x v = List.replicate (atomId q a w a') true) :
    (lit p sign).eval x v = rawLit w (a', sign) := by
  simp [lit, Stream.eval, hp, rawLit, unary, List.append_assoc]

private theorem eval_assert (w : Nat) (a' : Atom q a) (p : Stream) {x : Bits} {v : Env}
    (hp : p.eval x v = List.replicate (atomId q a w a') true) :
    (assert p).eval x v = raw w (assertVar a') := by
  simp [assert, clause, Stream.eval, eval_lit w a' p true hp, raw, rawClause, assertVar, trueLit]

private theorem eval_fixedChoice {n : Nat} (v : Env) (x : Bits) (p : Fin n → Stream)
    (name : Fin n → Atom q a) (hp : ∀ i, (p i).eval x v = List.replicate (atomId q a (v .width) (name i)) true) :
    (fixedChoice n p).eval x v = raw (v .width) (choiceRow n name) := by
  have hl (i : Fin n) (b : Bool) := eval_lit (v .width) (name i) (p i) b (hp i)
  simp only [fixedChoice, Stream.eval, eval_fixed, clause, List.singleton_append,
    choiceRow, raw, List.flatMap_cons, rawClause, List.flatMap_map, trueLit, Function.comp_def, hl]
  congr 1
  unfold every
  simp only [List.flatMap_assoc]
  apply flat_congr
  intro i _
  apply flat_congr
  intro j _
  by_cases e : i=j <;> simp [e, Stream.eval, hl, falseLit, rawClause, List.append_assoc]


private theorem appEq {x y z w : Bits} (a : x=y) (b : z=w) : x++z=y++w := by rw [a,b]

private theorem eval_initial (M : Turing q a) (x : Bits) (v : Env) (hz : v .zero=0) :
    (initial M).eval x v = raw (v .width) (initialC M x (v .width)) := by
  simp only [initial, Stream.eval, initialC, raw_append, raw_every]
  apply appEq
  · apply appEq
    · apply eval_assert
      simpa [tick, hz] using eval_state q a .zero false M.initial x v
    · apply eval_assert
      simpa [tick, hz] using eval_head q a .zero false (const 0) 0 x v rfl
  · apply flat_congr
    intro i _
    have h (d : Fin a) :
        (assert (tapeId q a .zero false .j d)).eval x (set v .j i.val) =
        raw (q:=q) (v .width) (assertVar (.tape 0 i.val d)) := by
      apply eval_assert
      simpa [set, tick, hz] using eval_tape q a .zero false .j d x (set v .j i.val)
    cases b : x[i.val]? with
    | none => simp [set, b, Turing.start, h]
    | some b' => cases b' <;> simp [set, b, Turing.start, h]

private theorem eval_headChoice (q a : Nat) (x : Bits) (v : Env) :
    (headChoice q a).eval x v =
      raw (v .width) (choiceRow (v .width) (fun i => Atom.head (q:=q) (a:=a) (v .t) i.val)) := by
  have h (env : Env) (i : Ref) (b : Bool) :
      (lit (headId q a .t false (ones i)) b).eval x env =
        rawLit (env .width) (Atom.head (q:=q) (a:=a) (env .t) (env i), b) := by
    apply eval_lit
    exact eval_head q a .t false (ones i) (env i) x env (eval_ones ..)
  simp only [headChoice, Stream.eval, clause, h, choiceRow, raw, List.flatMap_cons, rawClause,
    List.flatMap_map, every, List.flatMap_assoc, Function.comp_def, trueLit, List.singleton_append]
  simp only [set, reduceCtorEq, if_false, if_true]
  congr 1
  apply flat_congr
  intro i _
  apply flat_congr
  intro j _
  by_cases e : i=j
  · subst j; simp
  · simp [e, show i.val ≠ j.val from fun h => e (Fin.ext h), falseLit, rawClause, List.append_assoc]

private theorem eval_row (q a : Nat) (x : Bits) (v : Env) :
    (row q a).eval x v = raw (v .width) (rowC q a (v .width) (v .t)) := by
  simp only [row, Stream.eval, rowC, raw_append, raw_every, eval_headChoice]
  apply appEq
  · exact congrArg (· ++ _) (eval_fixedChoice v x _ _ (fun s => eval_state q a .t false s x v))
  · apply flat_congr
    intro j _
    exact eval_fixedChoice (set v .j j.val) x _ _
      (fun d => eval_tape q a .t false .j d x (set v .j j.val))

private theorem eval_effect (M : Turing q a) (s : Fin q) (d : Fin a) (b : Fin 2) (x : Bits) (v : Env)
    (hz : v .zero = 0) :
    (effect M s d b).eval x v = raw (v .width) (effectC M (v .t) (v .h) s d b) := by
  obtain ⟨s',d',mv,he⟩ : ∃ s' d' mv, M.transition s d (decodeBit b) = (s', d', mv) :=
    ⟨_, _, _, rfl⟩
  have hs (s : Fin q) (next sg : Bool) := eval_lit _ _ _ sg (eval_state q a .t next s x v)
  have hd (d : Fin a) (next sg : Bool) := eval_lit _ _ _ sg (eval_tape q a .t next .h d x v)
  have hh := eval_lit _ _ _ false (eval_head q a .t false (ones .h) _ x v (eval_ones ..))
  have hm := eval_lit _ _ _ true (eval_head q a .t true (movePos .h mv) _ x v (eval_move .h x v hz mv))
  have hb := eval_lit _ _ _ false (eval_choice q a .t b x v)
  simp [effect, effectC, he, clause, implies, Stream.eval, eval_fixed, hs, hd, hh, hm, hb,
    tick, raw_append, raw, rawClause, impliesVar, trueLit, falseLit, List.append_assoc]

private theorem eval_copy (q a : Nat) (d : Fin a) (x : Bits) (v : Env) :
    (implies [headId q a .t false (ones .h), tapeId q a .t false .j d]
        (tapeId q a .t true .j d)).eval x v =
    raw (q:=q) (v .width) (impliesVar [Atom.head (v .t) (v .h), .tape (v .t) (v .j) d]
      (.tape (v .t+1) (v .j) d)) := by
  have hh := eval_lit _ _ _ false (eval_head q a .t false (ones .h) _ x v (eval_ones ..))
  have hd (next sg : Bool) := eval_lit _ _ _ sg (eval_tape q a .t next .j d x v)
  simp [implies, clause, Stream.eval, hh, hd, tick, raw, rawClause, impliesVar, trueLit,
    falseLit, List.append_assoc]

private theorem eval_step (M : Turing q a) (x : Bits) (v : Env) (hz : v .zero=0) :
    (step M).eval x v = raw (v .width) (stepC M (v .width) (v .t)) := by
  simp only [step, Stream.eval, stepC, raw_append, raw_every, eval_fixed]
  apply appEq
  · apply appEq
    · exact eval_fixedChoice v x _ _ (fun b => eval_choice q a .t b x v)
    · apply flat_congr; intro h _
      apply flat_congr; intro s _
      apply flat_congr; intro d _
      apply flat_congr; intro b _
      exact eval_effect M s d b x (set v .h h.val) hz
  · apply flat_congr; intro h _
    apply flat_congr; intro j _
    by_cases e : j.val = h.val
    · simp [set, e, copyC, raw]
    · simp only [set, reduceCtorEq, if_true, if_false, e, copyC]
      apply flat_congr; intro d _
      exact eval_copy q a d x (set (set v .h h.val) .j j.val)

private theorem eval_accept (M : Turing q a) (x : Bits) (v : Env) (T : Nat) (hw : v .width=T+1) :
    (accepting M).eval x v = raw (v .width) (acceptC M T) := by
  have hs (env : Env) (s : Fin q) := eval_lit _ _ _ true (eval_state q a .t false s x env)
  simp [accepting, clause, Stream.eval, hs, acceptC, raw, rawClause, List.flatMap_assoc,
    List.flatMap_map, trueLit, set, hw, tick, Function.comp_def]
  generalize v .width = n at hw ⊢
  subst n
  rfl

/-- The closed stream program enumerates exactly the numbered Cook clauses and
    emits the self-delimiting CNF encoding used by the one-tape 3CNF stage. -/
theorem program_eval (M : Turing q a) (x : Bits) (T : Nat) :
    (program M).eval x (initialEnv T) = encodeCNF (numTableau M x T) := by
  have hrow (j : Fin (T+1)) := eval_row q a x (set (initialEnv T) .t j.val)
  have hstep (j : Fin T) := eval_step M x (set (initialEnv T) .t j.val) rfl
  have hhead : (header q a).eval x (initialEnv T) = unary (numAtoms q a (T+1)) := by
    simp [header, Stream.eval, initialEnv, set, flatMap_const, rep_times, numAtoms, unary]
  have hraw := raw_map (T+1) (Nat.succ_pos _) (tableau M x T) (allValid_tableau M x T)
  simp only [program, Stream.eval, hhead, eval_initial M x (initialEnv T) rfl, hrow, hstep,
    eval_accept M x (initialEnv T) T rfl, encodeCNF, numTableau, hraw]
  simp [tableau, raw_append, raw_every, set, initialEnv, List.append_assoc]

end DiceReduction.Cook.Bit.TableauStage
