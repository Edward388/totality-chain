/-
  lib/EsymAltKDet.lean — T46 shared library: the determinant of an exterior power,
    prd_altk     for n = m + 1 roots,  det(Lambda^(k+1) L) = (det L)^C(m, k)
    det_alt2     det(Lambda^2 L) = (det L)^(m)  for m + 1 roots   (C(m, 1) = m)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymAltKLen

namespace LibEsymAltKDet
open DetChain LibRing LibEsymAltK LibEsymSymDet LibBinom

section
variable {V : Type} (K : CRing V)

/-- **det(Lambda^(k+1) L) = (det L)^C(n-1, k).** -/
theorem prd_altk : ∀ (L : List V) (x : V) (k : Nat),
    prd K (altk K (x :: L) (k + 1)) = LibTlatUpPow.pw K (prd K (x :: L)) (C (ln L) k)
  | [], x, 0 => by
    show K.mul (K.mul x K.one) K.one = K.mul K.one (K.mul x K.one)
    lib_ring
  | [], _, _ + 1 => rfl
  | y :: L, x, 0 => by
    show prd K ((altk K (y :: L) 0).map (K.mul x) ++ altk K (y :: L) 1)
      = LibTlatUpPow.pw K (K.mul x (prd K (y :: L))) (C (ln L + 1) 0)
    rw [prd_app, prd_map, LibEsymAltKLen.ln_altk, prd_altk L y 0, C_zero_right, C_zero_right, altk_zero]
    show K.mul (K.mul (LibTlatUpPow.pw K x 1) (K.mul K.one K.one))
      (K.mul K.one (prd K (y :: L))) = K.mul K.one (K.mul x (prd K (y :: L)))
    show K.mul (K.mul (K.mul K.one x) (K.mul K.one K.one))
      (K.mul K.one (prd K (y :: L))) = K.mul K.one (K.mul x (prd K (y :: L)))
    lib_ring
  | y :: L, x, k + 1 => by
    show prd K ((altk K (y :: L) (k + 1)).map (K.mul x) ++ altk K (y :: L) (k + 1 + 1))
      = LibTlatUpPow.pw K (K.mul x (prd K (y :: L))) (C (ln L) k + C (ln L) (k + 1))
    rw [prd_app, prd_map, LibEsymAltKLen.ln_altk, prd_altk L y k, prd_altk L y (k + 1),
      LibEsymSymDet.pw_mul, LibEsymSymDet.pw_add K (prd K (y :: L)) (C (ln L) k) (C (ln L) (k + 1))]
    show K.mul (K.mul (LibTlatUpPow.pw K x (C (ln L) k + C (ln L) (k + 1))) _) _ = _
    lib_ring

/-- **det(Lambda^2 L) = (det L)^m for m + 1 roots.** -/
theorem det_alt2 (L : List V) (x : V) :
    prd K (altk K (x :: L) 2) = LibTlatUpPow.pw K (prd K (x :: L)) (C (ln L) 1) :=
  prd_altk K L x 1
end

end LibEsymAltKDet

#print axioms LibEsymAltKDet.prd_altk
#print axioms LibEsymAltKDet.det_alt2
