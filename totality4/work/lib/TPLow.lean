/-
  lib/TPLow.lean — T46 shared library (G956–G957): low coefficients of products with Xᵐ, Euler derivative and polynomials.

    coeff_Xpow_mul_low   d < m ⇒ [Xᵈ](Xᵐ·A) = 0
    dlt_poly             δ(Σ_{m∈l} ι(c_m)Xᵐ) = Σ_{m∈l} ι(m·c_m)Xᵐ
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TPLogDeriv
import lib.TPShift
import lib.QPoch
import lib.TPEval

namespace LibTPLow
open DetChain LibRing LibSum LibSemi LibTPoly LibTPChar LibTPDeriv LibTPLogDeriv LibTPEval

variable {R : Type} (K : CRing R) (N : Nat)

theorem coeff_Xpow_mul_low (A : TP R N) : ∀ m d, d < m → d ≤ N → coeff K N ((tpR K N).mul (pw (tpR K N) (X K N) m) A) d = K.zero
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | m + 1, d, h, hd => by
    have e : (tpR K N).mul (pw (tpR K N) (X K N) (m + 1)) A = (tpR K N).mul (X K N) ((tpR K N).mul (pw (tpR K N) (X K N) m) A) := by
      show (tpR K N).mul ((tpR K N).mul (pw (tpR K N) (X K N) m) (X K N)) A = _; lib_ring
    rw [e]
    cases d with
    | zero => exact LibTPEval.coeff_X_mul0 K N _
    | succ d =>
      rw [LibTPEval.coeff_X_mulS K N _ d hd]
      exact coeff_Xpow_mul_low A m d (Nat.lt_of_succ_lt_succ h) (Nat.le_of_succ_le hd)

theorem dlt_poly {A : Type} (c : A → R) (e : A → Nat) (l : List A) :
    dlt K N (sum (toSemi (tpR K N)) (fun a => (tpR K N).mul (iota K N (c a)) (pw (tpR K N) (X K N) (e a))) l)
      = sum (toSemi (tpR K N)) (fun a => (tpR K N).mul (iota K N (K.mul (castN K (e a)) (c a))) (pw (tpR K N) (X K N) (e a))) l := by
  rw [dlt_sum]
  refine sum_ext (toSemi (tpR K N)) _ _ (fun a => ?_) l
  rw [dlt_const_mul, dlt_Xpow, iota_mul]; lib_ring

end LibTPLow

#print axioms LibTPLow.coeff_Xpow_mul_low
#print axioms LibTPLow.dlt_poly
