import DiceReduction.FormulaLayoutBitQuery

namespace DiceReduction.FormulaLayoutBit
open Cook.Complexity (Bits)
open Query (ones)

inductive Word : Nat → Type
  | arg (i : Fin n) : Word n
  | bits (bs : Bits) : Word n
  | app (p q : Word n) : Word n
  | rev (p : Word n) : Word n
  | local (p : Word n) (q : Word (n+1)) : Word n
  | each (s : Word n) (zero one : Word (n+1)) : Word n
  | test (a b yes no : Word n) : Word n

namespace Word
abbrev Args (n : Nat) := Fin n → Bits
def cons (a : A) (v : Fin n→A) : Fin (n+1)→A := Fin.cases a v
abbrev z : Word (n+1) := .arg 0

def eval (v : Args n) : Word n → Bits
  | .arg i => v i
  | .bits bs => bs
  | .app p q => p.eval v ++ q.eval v
  | .rev p => (p.eval v).reverse
  | .local p q => q.eval (cons (p.eval v) v)
  | .each s a b => enumerate 0 (fun i bit => if bit then b.eval (cons (ones i) v)
      else a.eval (cons (ones i) v)) (s.eval v)
  | .test a b p q => if (a.eval v).length=(b.eval v).length then p.eval v else q.eval v

def renamed (f : Fin n→Fin m) : Word n → Word m
  | .arg i => .arg (f i)
  | .bits bs => .bits bs
  | .app p q => .app (renamed f p) (renamed f q)
  | .rev p => .rev (renamed f p)
  | .local p q => .local (renamed f p) (renamed (Fin.cases 0 (Fin.succ ∘ f)) q)
  | .each s a b => .each (renamed f s) (renamed (Fin.cases 0 (Fin.succ ∘ f)) a)
      (renamed (Fin.cases 0 (Fin.succ ∘ f)) b)
  | .test a b p q => .test (renamed f a) (renamed f b) (renamed f p) (renamed f q)

private theorem cons_comp (v : Fin m→A) (f : Fin n→Fin m) (x : A) :
    cons x v ∘ Fin.cases 0 (Fin.succ ∘ f) = cons x (v ∘ f) := by funext j; exact Fin.cases rfl (fun _ => rfl) j

theorem eval_renamed (s : Word n) (v : Args m) (f : Fin n→Fin m) :
    (s.renamed f).eval v = s.eval (v ∘ f) := by
  induction s generalizing m with
  | arg | bits => rfl
  | app | rev | test => simp [renamed,eval, *]
  | «local» | each => simp [renamed,eval, *,cons_comp]

def wk (p : Word n) : Word (n+1) := renamed Fin.succ p
@[simp] theorem eval_wk (p : Word n) (v : Args n) (x : Bits) : p.wk.eval (cons x v) = p.eval v := by
  rw [wk,eval_renamed];rfl
@[simp] theorem eval_z (v : Args n) (x : Bits) : z.eval (cons x v)=x := rfl

def code (v : Fin n→Nat) (next : Nat) : Word n → Query.Expr
  | .arg i => Query.copy (v i)
  | .bits bs => .bits bs
  | .app p q => .cat (code v next p) (code v next q)
  | .rev p => Query.reverse (code v next p)
  | .local p q => Query.letWord next (code v next p) (code (cons next v) (next+1) q)
  | .each s a b => Query.letWord next (code v next s) (.each next (next+1)
      (code (cons (next+1) v) (next+2) a) (code (cons (next+1) v) (next+2) b))
  | .test a b p q => Query.letWord next (code v next a) (Query.letWord (next+1) (code v (next+1) b)
      (.equal next (next+1) (code v (next+2) p) (code v (next+2) q)))

private theorem save_old (v : Fin n→Nat) (hi : ∀ i, v i < t) (env : Query.Env) (bs : Bits) :
    Query.save env t bs ∘ v = env ∘ v := by
  funext i; simp [Query.save,Function.comp_def,Nat.ne_of_lt (hi i)]
private theorem save_cons (v : Fin n→Nat) (hi : ∀ i, v i < t) (env : Query.Env) (bs : Bits) :
    Query.save env t bs ∘ cons t v = cons bs (env ∘ v) := by
  funext j; refine Fin.cases ?_ (fun i => ?_) j
  · simp [Query.save,cons,Function.comp_def]
  · simp [Query.save,cons,Function.comp_def,Nat.ne_of_lt (hi i)]

theorem eval_code (p : Word n) (v : Fin n→Nat) (env : Query.Env) (hi : ∀ i, v i < t) :
    (p.code v t).eval env = p.eval (env ∘ v) := by
  induction p generalizing t env with
  | arg | bits => simp [code,eval,Function.comp_def,Query.Expr.eval]
  | app | rev => simp [code,eval,Query.Expr.eval, *,hi]
  | @«local» n p q ip iq =>
    have bound : ∀ i, cons t v i < t+1 := Fin.cases (by simp [cons]) (fun i => Nat.lt_trans (hi i) (Nat.lt_succ_self _))
    simp [code,eval,ip _ _ hi,iq _ _ bound,save_cons v hi]
  | @each n s a b ih ia ib =>
    have bound : ∀ i, cons (t+1) v i < t+2 := Fin.cases (by simp [cons]) (fun i => by change v i < t+2;have := hi i;omega)
    have hi' : ∀ i, v i<t+1 := fun i => Nat.lt_trans (hi i) (Nat.lt_succ_self _)
    simp only [code,Query.eval_letWord,Query.Expr.eval,ih _ _ hi,ia _ _ bound,ib _ _ bound,
      save_cons v hi',save_old v hi,eval]
    simp [Query.save]
  | test a b p q ha hb hp hq =>
    have h1 : ∀ i, v i<t+1 := fun i => Nat.lt_trans (hi i) (Nat.lt_succ_self _)
    have h2 : ∀ i, v i<t+2 := fun i => Nat.lt_trans (h1 i) (Nat.lt_succ_self _)
    simp only [code,Query.eval_letWord,Query.Expr.eval,ha _ _ hi,hb _ _ h1,hp _ _ h2,hq _ _ h2,
      save_old v hi,save_old v h1,eval]
    simp [Query.save]

def transduction (p : Word 1) : Cook.Complexity.Transduction (fun bs => p.eval (fun _ => bs)) := by
  let e := code (fun _ => 0) 1 p
  have eq : (fun bs => e.eval (fun _ => bs)) = fun bs => p.eval (fun _ => bs) :=
    funext fun bs => eval_code p _ (fun _ => bs) (fun _ => by decide : ∀ _ : Fin 1, 0<1)
  exact eq ▸ Query.transduction e

end Word
end DiceReduction.FormulaLayoutBit
