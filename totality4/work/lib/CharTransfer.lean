/-
  lib/CharTransfer.lean — T46 shared library, cycle 738 (G633, G634): the coefficient transfer principle and transpose.

    c_transfer   det(I − X·ιA) = det(I − X·ιB) in TP k (size n, k ≤ n) ⇒ c_k(A) = c_k(B)
    idM_symm     I_ij = I_ji
    c_trans      c_k(Mᵀ) = c_k(M)   (any k, n)
  Lean 4 core only, no axioms.
-/
import lib.CharSim
import lib.DetTrans

namespace LibCharTransfer
open DetChain LibRing LibSum LibDet LibTPoly LibTPChar

variable {R : Type} (K : CRing R)

/-- **Transfer principle.** -/
theorem c_transfer (n k : Nat) (hk : k < n + 1) (A B : Nat → Nat → R)
    (h : det (tpR K k) n (LibEulerSum.imx (tpR K k) (fun i j => iota K k (A i j)) (X K k))
       = det (tpR K k) n (LibEulerSum.imx (tpR K k) (fun i j => iota K k (B i j)) (X K k))) :
    LibCharPolyC.c K k n A = LibCharPolyC.c K k n B := by
  have e := congrArg (fun T => coeff K k T k) h
  have hh := (coeff_char K k n k (Nat.le_refl k) hk A).symm.trans (e.trans (coeff_char K k n k (Nat.le_refl k) hk B))
  have hsq : K.mul (sg K k) (sg K k) = K.one := LibPrincMinor.sg_sq K k
  calc LibCharPolyC.c K k n A
      = K.mul (K.mul (sg K k) (sg K k)) (LibCharPolyC.c K k n A) := by rw [hsq]; exact (K.one_mul _).symm
    _ = K.mul (sg K k) (K.mul (sg K k) (LibCharPolyC.c K k n A)) := K.mul_assoc _ _ _
    _ = K.mul (sg K k) (K.mul (sg K k) (LibCharPolyC.c K k n B)) := by rw [hh]
    _ = K.mul (K.mul (sg K k) (sg K k)) (LibCharPolyC.c K k n B) := (K.mul_assoc _ _ _).symm
    _ = LibCharPolyC.c K k n B := by rw [hsq]; exact K.one_mul _

theorem idM_symm (i j : Nat) : idM K i j = idM K j i := by
  show LibLegSum.indK (toSemi K) (decide (i = j)) = LibLegSum.indK (toSemi K) (decide (j = i))
  cases Nat.decEq i j with
  | isTrue e => subst e; rfl
  | isFalse e => rw [decide_eq_false e, decide_eq_false (fun h => e h.symm)]

/-- **c_k(Mᵀ) = c_k(M).** -/
theorem c_trans (n k : Nat) (M : LibMat.Mat R) :
    LibCharPolyC.c K k n (LibMat.trans M) = LibCharPolyC.c K k n M := by
  cases Nat.lt_or_ge k (n + 1) with
  | inr hk => exact (LibCoefMult.c_vanish K n _ k hk).trans (LibCoefMult.c_vanish K n M k hk).symm
  | inl hk =>
    apply c_transfer K n k hk
    refine Eq.trans (det_ext (tpR K k) n _ (LibMat.trans (LibEulerSum.imx (tpR K k) (fun i j => iota K k (M i j)) (X K k)))
      (fun i j _ _ => ?_)) (LibDetTrans.det_trans (tpR K k) n _)
    show (tpR K k).add (idM (tpR K k) i j) _ = (tpR K k).add (idM (tpR K k) j i) _
    rw [idM_symm (tpR K k) i j]; rfl

end LibCharTransfer

#print axioms LibCharTransfer.c_transfer
#print axioms LibCharTransfer.c_trans

#print axioms LibCharTransfer.idM_symm
