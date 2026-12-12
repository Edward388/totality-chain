/-
  T330 piece 679. found/Pnp679 -- circuits as straight-line programs of formulas, and P/poly
  (route (a)-3, step (a3-1), PNP_MAP 2026-12-11 46: the bridge NP not in P/poly => P != NP for the
  circuit form of the Williams method).

  A circuit is a list of wires; each wire is a formula (Pnp314.FmV) over the inputs (.inl i) and
  the earlier wires (.inr w). evalC x C gives the values of all wires in order; its size is the sum
  of the gate counts plus one per wire. Running a circuit C1 ++ C2 runs C1 and then C2 on top
  (evalC_app), and earlier wires keep their values (nth_evalC). InPpoly L says that for a polynomial
  e and every length n some circuit of size at most e(n) computes L on the inputs of length n at
  one of its wires.
    * Circ, rdW, accC, evalC, sizeC, InPpoly;
    * len_accC, accC_app, evalC_app, nthW_app, nth_evalC.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp314
import found.Pnp191
import found.Pnp650

namespace Found.Pnp679

open Found.Pnp3 (PE pe)
open Found.Pnp314 (FmV evV gatesV)
open Found.Pnp191 (asg)
open Found.Pnp650 (len_app)

/-- A circuit: each wire a formula over the inputs and the earlier wires. -/
abbrev Circ := List (FmV (Sum Nat Nat))

/-- The value of wire w among the values vs (false past the end). -/
def rdW : List Bool -> Nat -> Bool
  | [], _ => false
  | v :: _, 0 => v
  | _ :: vs, w + 1 => rdW vs w

/-- The value of a variable: an input bit or an earlier wire. -/
def rdV (x : Nat -> Bool) (vs : List Bool) : Sum Nat Nat -> Bool
  | .inl i => x i
  | .inr w => rdW vs w

/-- Run the wires on top of the values vs. -/
def accC (x : Nat -> Bool) : List Bool -> Circ -> List Bool
  | vs, [] => vs
  | vs, g :: C => accC x (vs ++ [evV (rdV x vs) g]) C

/-- The values of all wires. -/
def evalC (x : Nat -> Bool) (C : Circ) : List Bool := accC x [] C

/-- The size: gates plus one per wire. -/
def sizeC : Circ -> Nat
  | [] => 0
  | g :: C => gatesV g + 1 + sizeC C

/-- L has circuits of polynomial size. -/
def InPpoly (L : List Bool -> Bool) : Prop :=
  Exists fun e : PE => forall n : Nat, Exists fun C : Circ => Exists fun o : Nat =>
    sizeC C <= pe e n /\ forall x : List Bool, x.length = n -> rdW (evalC (asg x) C) o = L x

theorem len_accC (x : Nat -> Bool) : forall (vs : List Bool) (C : Circ), (accC x vs C).length = vs.length + C.length
  | vs, [] => rfl
  | vs, g :: C => by
    show (accC x (vs ++ [evV (rdV x vs) g]) C).length = vs.length + (C.length + 1)
    rw [len_accC x _ C, len_app]
    show vs.length + 1 + C.length = vs.length + (C.length + 1)
    rw [Nat.add_assoc, Nat.add_comm 1]

theorem accC_app (x : Nat -> Bool) : forall (vs : List Bool) (C1 C2 : Circ),
    accC x vs (C1 ++ C2) = accC x (accC x vs C1) C2
  | _, [], _ => rfl
  | vs, g :: C1, C2 => accC_app x (vs ++ [evV (rdV x vs) g]) C1 C2

/-- Running C1 ++ C2 runs C2 on the values of C1. -/
theorem evalC_app (x : Nat -> Bool) (C1 C2 : Circ) : evalC x (C1 ++ C2) = accC x (evalC x C1) C2 :=
  accC_app x [] C1 C2

theorem nthW_app : forall (vs ws : List Bool) (w : Nat), w < vs.length -> rdW (vs ++ ws) w = rdW vs w
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => rfl
  | _ :: vs, ws, w + 1, h => nthW_app vs ws w (Nat.lt_of_succ_lt_succ h)

/-- Earlier wires keep their values. -/
theorem nth_evalC (x : Nat -> Bool) : forall (vs : List Bool) (C : Circ) (w : Nat), w < vs.length ->
    rdW (accC x vs C) w = rdW vs w
  | _, [], _, _ => rfl
  | vs, g :: C, w, h => by
    show rdW (accC x (vs ++ [evV (rdV x vs) g]) C) w = rdW vs w
    have h1 : w < (vs ++ [evV (rdV x vs) g]).length := by
      rw [len_app]; exact Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)
    rw [nth_evalC x _ C w h1, nthW_app vs _ w h]

end Found.Pnp679

#print axioms Found.Pnp679.len_accC
#print axioms Found.Pnp679.accC_app
#print axioms Found.Pnp679.evalC_app
#print axioms Found.Pnp679.nthW_app
#print axioms Found.Pnp679.nth_evalC
