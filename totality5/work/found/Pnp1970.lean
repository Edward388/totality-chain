/-
  T330 piece 1970. found/Pnp1970 -- reading the constant registers after the head (route (a)-2, concrete
  checker H10-m): notIn i ps says that no pair of ps names register i (written as a recursive conjunction, so a
  concrete list is checked pair by pair). applyR_notIn: such a register keeps its value. applyR_mid: a register
  named once, by the pair (r, v) in the middle of the list, and empty before, ends with v.

  notIn, applyR_notIn, applyR_mid.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1961
import found.Pnp1294

namespace Found.Pnp1970

set_option autoImplicit false

open Found.Pnp20 (upd upd_same upd_other)
open Found.Pnp1961 (applyR)

def notIn (i : Nat) : List (Nat × List Bool) -> Prop
  | [] => True
  | p :: ps => Nat.beq i p.1 = false /\ notIn i ps

theorem applyR_notIn (i : Nat) : forall (ps : List (Nat × List Bool)) (x : Nat -> List Bool), notIn i ps ->
    applyR ps x i = x i
  | [], _, _ => rfl
  | p :: ps, x, h => by
    show applyR ps (upd x p.1 (p.2 ++ x p.1)) i = x i
    rw [applyR_notIn i ps _ h.2]
    exact upd_other x p.1 i _ h.1

theorem applyR_mid (r : Nat) (v : List Bool) (rest : List (Nat × List Bool)) (hr : notIn r rest) :
    forall (pre : List (Nat × List Bool)) (x : Nat -> List Bool), notIn r pre -> x r = [] ->
      applyR (pre ++ (r, v) :: rest) x r = v
  | [], x, _, hx => by
    show applyR rest (upd x r (v ++ x r)) r = v
    rw [applyR_notIn r rest _ hr, upd_same, hx]
    exact Found.Pnp1294.app_nil2 v
  | p :: pre, x, hp, hx => by
    show applyR (pre ++ (r, v) :: rest) (upd x p.1 (p.2 ++ x p.1)) r = v
    exact applyR_mid r v rest hr pre _ hp.2 ((upd_other x p.1 r _ hp.1).trans hx)

end Found.Pnp1970

#print axioms Found.Pnp1970.notIn
#print axioms Found.Pnp1970.applyR_notIn
#print axioms Found.Pnp1970.applyR_mid
