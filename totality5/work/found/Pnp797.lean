/-
  T330 piece 797. found/Pnp797 -- evaluating formulas in postfix with one stack (route (a)-3, CVP:
  the loop form of circuit evaluation, one stack operation per token, toward CVP in P_RM).

  pf f lists the tokens of a formula in postfix order (variables and constants push a value, a
  negation replaces the top, a binary gate replaces the top two). runTok processes tokens one at a
  time on a stack of Booleans. Running the tokens of f on any stack s pushes the value of f
  (run_pf), so the value of a formula is the single entry left by its tokens (eval_pf). A circuit
  is evaluated wire by wire the same way, each wire's tokens reading earlier wire values by index.
    * Tok, pf, tokStep, runTok; run_app, run_pf, eval_pf.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp679

namespace Found.Pnp797

open Found.Pnp314 (FmV evV)

inductive Tok (V : Type) where
  | var : V -> Tok V
  | cst : Bool -> Tok V
  | neg : Tok V
  | and : Tok V
  | or : Tok V

def pf {V : Type} : FmV V -> List (Tok V)
  | .var v => [.var v]
  | .cst b => [.cst b]
  | .neg f => pf f ++ [.neg]
  | .and f g => pf f ++ pf g ++ [.and]
  | .or f g => pf f ++ pf g ++ [.or]

/-- One token on the stack (a missing operand reads as false). -/
def tokStep {V : Type} (a : V -> Bool) : Tok V -> List Bool -> List Bool
  | .var v, s => a v :: s
  | .cst b, s => b :: s
  | .neg, [] => [true]
  | .neg, x :: s => (!x) :: s
  | .and, [] => [false]
  | .and, [_] => [false]
  | .and, y :: x :: s => (x && y) :: s
  | .or, [] => [false]
  | .or, [y] => [y]
  | .or, y :: x :: s => (x || y) :: s

def runTok {V : Type} (a : V -> Bool) : List (Tok V) -> List Bool -> List Bool
  | [], s => s
  | t :: ts, s => runTok a ts (tokStep a t s)

theorem run_app {V : Type} (a : V -> Bool) : forall (ts us : List (Tok V)) (s : List Bool),
    runTok a (ts ++ us) s = runTok a us (runTok a ts s)
  | [], _, _ => rfl
  | t :: ts, us, s => run_app a ts us (tokStep a t s)

theorem run_pf {V : Type} (a : V -> Bool) : forall (f : FmV V) (s : List Bool),
    runTok a (pf f) s = evV a f :: s
  | .var _, _ => rfl
  | .cst _, _ => rfl
  | .neg f, s => by
    show runTok a (pf f ++ [.neg]) s = _
    rw [run_app, run_pf a f s]
    rfl
  | .and f g, s => by
    show runTok a (pf f ++ pf g ++ [.and]) s = _
    rw [run_app, run_app, run_pf a f s, run_pf a g]
    rfl
  | .or f g, s => by
    show runTok a (pf f ++ pf g ++ [.or]) s = _
    rw [run_app, run_app, run_pf a f s, run_pf a g]
    rfl

theorem eval_pf {V : Type} (a : V -> Bool) (f : FmV V) : runTok a (pf f) [] = [evV a f] :=
  run_pf a f []

end Found.Pnp797

#print axioms Found.Pnp797.run_app
#print axioms Found.Pnp797.run_pf
#print axioms Found.Pnp797.eval_pf
