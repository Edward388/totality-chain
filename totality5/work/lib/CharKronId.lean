/-
  lib/CharKronId.lean — T46 shared library, cycle 742 (G637): c_k(A ⊗ I_m) are the coefficients of det(I − xA)^m.

    c_kron_id_pow   k < mn + 1:  (−1)^k c_k(fl(A ⊗ I_m)) = [x^k] (det(I − xA))^m   (in R[x]/(x^{k+1}))
  Lean 4 core only, no axioms.
-/
import lib.CharSymConj
import lib.KronEuler

namespace LibCharKronId
open DetChain LibRing LibSum LibDet LibTPoly LibTPChar LibKron LibKronDetGen

variable {R : Type} (K : CRing R)

/-- **c_k(A ⊗ I_m) is the k-th coefficient of det(I − xA)^m (with sign).** -/
theorem c_kron_id_pow (n' m' k : Nat) (hk : k < (m' + 1) * (n' + 1) + 1) (A : Nat → Nat → R) :
    K.mul (sg K k) (LibCharPolyC.c K k ((m' + 1) * (n' + 1)) (fl (m' + 1) (kron K A (idM K))))
      = coeff K k (pw (tpR K k) (det (tpR K k) (n' + 1) (LibEulerSum.imx (tpR K k) (fun i j => iota K k (A i j)) (X K k))) (m' + 1)) k := by
  rw [← coeff_char K k _ k (Nat.le_refl k) hk]
  refine congrArg (fun T => coeff K k T k) (Eq.trans (det_ext (tpR K k) _ _ _ (fun p q _ _ => ?_))
    (LibKronEuler.euler_AI (tpR K k) (fun i j => iota K k (A i j)) n' m' (X K k)))
  show (tpR K k).add (idM (tpR K k) p q) ((tpR K k).neg ((tpR K k).mul (X K k) (iota K k (K.mul _ _))))
    = (tpR K k).add (idM (tpR K k) p q) ((tpR K k).neg ((tpR K k).mul (X K k) ((tpR K k).mul _ _)))
  rw [iota_mul K k, LibDetHom.idM_map K (tpR K k) (iota K k) (iota_add K k) (iota_mul K k) (iota_neg K k) (iota_zero K k) (iota_one K k)]

end LibCharKronId

#print axioms LibCharKronId.c_kron_id_pow
