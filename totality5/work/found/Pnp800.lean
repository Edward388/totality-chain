/-
  T330 piece 800. found/Pnp800 -- circuits evaluated token by token (route (a)-3, CVP: a circuit as
  one token stream with wire separators, evaluated with one stack and the list of wire values).

  pfC C lists, wire by wire, the postfix tokens of each wire followed by an end-of-wire mark.
  runC walks the stream with a value stack and the wire values so far: tokens act on the stack
  (variables read the input or an earlier wire), an end mark moves the top of the stack to the end
  of the wire values. Walking pfC C from an empty stack gives the wire values of the circuit
  (runC_pfC, evalC_tok), so circuit evaluation is a single left-to-right pass.
    * CT, pfC, headB, runC; runC_tok, runC_wire, runC_pfC, evalC_tok.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp797

namespace Found.Pnp800

open Found.Pnp314 (FmV evV)
open Found.Pnp679 (Circ rdV accC evalC)
open Found.Pnp797 (Tok pf tokStep runTok run_pf)

inductive CT where
  | tok : Tok (Sum Nat Nat) -> CT
  | endW : CT

def pfC : Circ -> List CT
  | [] => []
  | g :: C => (pf g).map CT.tok ++ CT.endW :: pfC C

def headB : List Bool -> Bool
  | [] => false
  | b :: _ => b

/-- The pass: input x, stack s, wire values vs. -/
def runC (x : Nat -> Bool) : List CT -> List Bool -> List Bool -> List Bool
  | [], _, vs => vs
  | .tok t :: ts, s, vs => runC x ts (tokStep (rdV x vs) t s) vs
  | .endW :: ts, s, vs => runC x ts [] (vs ++ [headB s])

theorem runC_tok (x : Nat -> Bool) (vs : List Bool) : forall (ts : List (Tok (Sum Nat Nat))) (us : List CT) (s : List Bool),
    runC x (ts.map CT.tok ++ us) s vs = runC x us (runTok (rdV x vs) ts s) vs
  | [], _, _ => rfl
  | t :: ts, us, s => runC_tok x vs ts us (tokStep (rdV x vs) t s)

theorem runC_wire (x : Nat -> Bool) (vs : List Bool) (g : FmV (Sum Nat Nat)) (us : List CT) :
    runC x ((pf g).map CT.tok ++ CT.endW :: us) [] vs = runC x us [] (vs ++ [evV (rdV x vs) g]) := by
  rw [runC_tok, run_pf]
  rfl

theorem runC_pfC (x : Nat -> Bool) : forall (C : Circ) (vs : List Bool), runC x (pfC C) [] vs = accC x vs C
  | [], _ => rfl
  | g :: C, vs => by
    show runC x ((pf g).map CT.tok ++ CT.endW :: pfC C) [] vs = accC x (vs ++ [evV (rdV x vs) g]) C
    rw [runC_wire]
    exact runC_pfC x C _

theorem evalC_tok (x : Nat -> Bool) (C : Circ) : runC x (pfC C) [] [] = evalC x C :=
  runC_pfC x C []

end Found.Pnp800

#print axioms Found.Pnp800.runC_tok
#print axioms Found.Pnp800.runC_wire
#print axioms Found.Pnp800.runC_pfC
#print axioms Found.Pnp800.evalC_tok
