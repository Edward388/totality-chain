/-
  lib/TPEulerLog.lean — T46 shared library (G966): logarithmic derivative of Euler products and divisor sums (truncated ring).

    shN_lo, shN_hi      values of shN m f (shift by m)
    dlt_um              δ(1 − Xᵐ) = −m·Xᵐ      (build(um m) = 1 − Xᵐ, build(shN m δ₀) = Xᵐ)
    logder_term         δ(1 − Xᵐ)·(1 − Xᵐ)⁻¹ = −m·Lm   (Lm = Xᵐ/(1 − Xᵐ))
    euler_logder_sigma  1 ≤ n ≤ N:  [Xⁿ] Σ_{m≤n} δ(1 − Xᵐ)(1 − Xᵐ)⁻¹ = −σ₁(n)      (−q∂_q log (q;q)_∞ = Σ σ₁(n)qⁿ)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TPLambert2
import lib.TPDeriv

namespace LibTPEulerLog
open DetChain LibRing LibSum LibSemi LibNewton LibCvAlg LibTPoly LibTPChar LibTPInv LibTPLambert LibTPLambert2 LibTPDeriv

variable {R : Type} (K : CRing R)

theorem shN_lo (f : Nat → R) : ∀ m d, d < m → shN K m f d = K.zero
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | m + 1, 0, _ => rfl
  | m + 1, d + 1, h => shN_lo f m d (Nat.lt_of_succ_lt_succ h)

theorem shN_hi (f : Nat → R) : ∀ m j, shN K m f (m + j) = f j
  | 0, j => by rw [Nat.zero_add]; rfl
  | m + 1, j => by
    rw [show m + 1 + j = (m + j) + 1 by lib_nat]
    exact shN_hi f m j

theorem castN_shN (m d : Nat) : K.mul (castN K d) (shN K m (dl K K.one) d) = K.mul (castN K m) (shN K m (dl K K.one) d) := by
  cases Nat.lt_or_ge d m with
  | inl h => rw [shN_lo K _ m d h]; lib_ring
  | inr h =>
    obtain ⟨j, rfl⟩ := LibNatSub.le_ex h
    rw [shN_hi K _ m j]
    cases j with
    | zero => rfl
    | succ j => show K.mul _ K.zero = K.mul _ K.zero; lib_ring

variable (N : Nat)

theorem dlt_um (m : Nat) (hm : 0 < m) :
    dlt K N (build N (um K m)) = (tpR K N).neg ((tpR K N).mul (iota K N (castN K m)) (build N (shN K m (dl K K.one)))) := by
  apply tp_ext K N
  intro d hd
  rw [coeff_dlt K N _ d hd]
  rw [show coeff K N ((tpR K N).neg ((tpR K N).mul (iota K N (castN K m)) (build N (shN K m (dl K K.one))))) d
      = K.neg (coeff K N ((tpR K N).mul (iota K N (castN K m)) (build N (shN K m (dl K K.one)))) d) from coeff_build K N _ d hd]
  rw [coeff_build K N _ d hd, coeff_iota_mul K N _ _ d hd, coeff_build K N _ d hd]
  show K.mul (castN K d) (K.add (dl K K.one d) (K.neg (shN K m (dl K K.one) d))) = _
  have e0 : K.mul (castN K d) (dl K K.one d) = K.zero := by
    cases d with
    | zero => show K.mul K.zero K.one = K.zero; lib_ring
    | succ d => show K.mul _ K.zero = K.zero; lib_ring
  have e := castN_shN K m d
  have : K.mul (castN K d) (K.add (dl K K.one d) (K.neg (shN K m (dl K K.one) d)))
      = K.add (K.mul (castN K d) (dl K K.one d)) (K.neg (K.mul (castN K d) (shN K m (dl K K.one) d))) := by lib_ring
  rw [this, e0, e]; lib_ring

theorem logder_term (m : Nat) (hm : 0 < m) :
    (tpR K N).mul (dlt K N (build N (um K m))) (build N (gm K m)) = (tpR K N).neg ((tpR K N).mul (iota K N (castN K m)) (Lm K N m)) := by
  rw [dlt_um K N m hm]
  show _ = (tpR K N).neg ((tpR K N).mul _ ((tpR K N).mul (build N (shN K m (dl K K.one))) (build N (gm K m))))
  lib_ring

/-- **The coefficients of −q∂_q log (q;q) are σ₁.** -/
theorem euler_logder_sigma (n : Nat) (h1 : 1 ≤ n) (hn : n ≤ N) :
    coeff K N (sum (toSemi (tpR K N)) (fun j => (tpR K N).mul (dlt K N (build N (um K (j + 1)))) (build N (gm K (j + 1)))) (rng n)) n
      = K.neg (sum (toSemi K) (fun d => castN K d) (LibDivs.divs n)) := by
  rw [sum_ext (toSemi (tpR K N)) _ _ (fun j => logder_term K N (j + 1) (Nat.succ_pos j))]
  rw [LibSum.sum_neg (tpR K N)]
  show coeff K N ((tpR K N).neg _) n = _
  have hneg : ∀ A : TP R N, coeff K N ((tpR K N).neg A) n = K.neg (coeff K N A n) := fun A => coeff_build K N _ n hn
  rw [hneg, lambert_divs K N (fun m => castN K m) n h1 hn]

end LibTPEulerLog

#print axioms LibTPEulerLog.shN_hi
#print axioms LibTPEulerLog.dlt_um
#print axioms LibTPEulerLog.logder_term
#print axioms LibTPEulerLog.euler_logder_sigma

#print axioms LibTPEulerLog.shN_lo
#print axioms LibTPEulerLog.castN_shN
