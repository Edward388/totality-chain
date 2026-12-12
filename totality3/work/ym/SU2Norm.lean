/-
  ym/SU2Norm — T45C-CL1-G-b step 4b: the bond-moving product coefficient divided by the dimension, without division.
  If d_k c_k = P_k (d_k = k + 1) and P_k ≤ A A' (d_k y^{2k}) Q_k (the form of ym/SU2Step.step_su2), then
      c_k ≤ A A' y^{2k} Q_k,
  by cancelling the positive factor d_k (YMChain.ORing.pos_cancel, IdThmR.cN_pos).
    norm_le     the statement above
  Lean 4 core only, no axioms.
-/
import ym.SU2Step
import ym.IdThmR

namespace SU2Norm

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- **normalised coefficient bound** -/
theorem norm_le (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (A A' y Q c P : R) (k : Nat)
    (hc : K.mul (cN K (k + 1)) c = P)
    (hP : O.le P (K.mul (K.mul A A') (K.mul (K.mul (cN K (k + 1)) (pwR K y (k + k))) Q))) :
    O.le c (K.mul (K.mul A A') (K.mul (pwR K y (k + k)) Q)) := by
  apply O.pos_cancel _ _ (cN K (k + 1)) (B2Box.cN_nn K O h1 _) (IdThmR.cN_pos K O h1 h10 k)
  rw [K.mul_comm c, hc]
  have e : K.mul (K.mul (K.mul A A') (K.mul (pwR K y (k + k)) Q)) (cN K (k + 1)) =
      K.mul (K.mul A A') (K.mul (K.mul (cN K (k + 1)) (pwR K y (k + k))) Q) := by lib_ring
  rw [e]; exact hP

end SU2Norm

#print axioms SU2Norm.norm_le
