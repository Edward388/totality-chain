/-
  T333 piece Mot94. found/Mot94 -- the linear substitution y_i -> b_i + c_i x into a polynomial in
  k variables, as a one-variable polynomial over F (toward Noether normalization), and one Horner
  step: multiplying by b + c x raises the degree bound by one, and the new top coefficient is c
  times the old one (lin_step).
    * hornerL, hd0, tl0, subL; coef_lin2, lin_step.
  Written with ASCII forms only. CIC dependence: definitional proof irrelevance (through Mot60).
-/
import found.Mot93

namespace Found.Mot94

open DetChain (CRing add_zero' mul_zero)
open Found.Mot1 (Fld)
open Found.Mot57 (coef)
open Found.Mot58 (addR scal mulR coef_add coef_scal)
open Found.Mot88 (tow)
open Found.Mot93 (DegLe deg_add deg_cons)

section
variable {R : Type} (K : CRing R)

/-- Horner evaluation of a list of one-variable polynomials at beta. -/
def hornerL (beta : List R) : List (List R) -> List R
  | [] => []
  | u :: us => addR K u (mulR K beta (hornerL beta us))

def hd0 : List R -> R
  | [] => K.zero
  | a :: _ => a

def tl0 : List R -> List R
  | [] => []
  | _ :: l => l

/-- (b + c x) h has coefficient b h_(j+1) + c h_j at j + 1. -/
theorem coef_lin2 (b c : R) (h : List R) (j : Nat) :
    coef K (mulR K [b, c] h) (j + 1) = K.add (K.mul b (coef K h (j + 1))) (K.mul c (coef K h j)) := by
  show coef K (addR K (scal K b h) (K.zero :: addR K (scal K c h) (K.zero :: mulR K [] h))) (j + 1) = _
  rw [coef_add, coef_scal]
  show K.add (K.mul b (coef K h (j + 1))) (coef K (addR K (scal K c h) [K.zero]) j) = _
  rw [coef_add, coef_scal]
  have z : coef K [K.zero] j = K.zero := by cases j <;> rfl
  rw [z, add_zero']

/-- One Horner step: degree bound + 1, top coefficient times c. -/
theorem lin_step (b c : R) (h : List R) (D : Nat) (hd : DegLe K h D) :
    DegLe K (mulR K [b, c] h) (D + 1) /\ coef K (mulR K [b, c] h) (D + 1) = K.mul c (coef K h D) := by
  refine ⟨fun j hj => ?_, ?_⟩
  · cases j with
    | zero => exact absurd hj (Nat.not_lt_zero _)
    | succ j' =>
      rw [coef_lin2, hd (j' + 1) (Nat.lt_trans (Nat.lt_of_succ_lt_succ hj) (Nat.lt_succ_self j')),
        hd j' (Nat.lt_of_succ_lt_succ hj), mul_zero, mul_zero, K.zero_add]
  · rw [coef_lin2, hd (D + 1) (Nat.lt_succ_self D), mul_zero, K.zero_add]

end

section
variable {R : Type} (F : Fld R)

/-- f(b_k + c_k x, ..., b_1 + c_1 x) as a one-variable polynomial; missing coordinates are 0. -/
def subL : (k : Nat) -> List R -> List R -> (tow F k).T -> List R
  | 0, _, _, a => [a]
  | k + 1, b, c, p => hornerL F.toCRing [hd0 F.toCRing b, hd0 F.toCRing c] (p.1.map (subL k (tl0 b) (tl0 c)))

end

end Found.Mot94

#print axioms Found.Mot94.coef_lin2
#print axioms Found.Mot94.lin_step
