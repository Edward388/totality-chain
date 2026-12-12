/-
  bsd/PDeg.lean — BSD goal T39F-E1c-2 (third piece): degrees in ℚ[t]. A polynomial whose coefficients vanish above
  k and whose coefficient at k is nonzero has normalized length k + 1 (len_of_top), and lengths add under
  multiplication of nonzero polynomials (len_mul: (pnorm (a·b)).length = n + m + 1 when a, b have normalized
  lengths m + 1, n + 1), from the top coefficient of a product (T39FE3.pmul_top) and ℚ having no zero divisors.
    len_of_top, len_mul
  Lean 4 core plus bsd/KDiv. Proofs by hand.
-/
import bsd.KDiv

namespace PDeg
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem

/-- Top coefficient at k ⇒ normalized length k + 1. -/
theorem len_of_top (x : QP) (k : Nat) (hv : Van x k) (hc : (coef x k).num ≠ 0) : (pnorm x).length = k + 1 := by
  have up : (pnorm x).length ≤ k + 1 := len_le_of_van x (k + 1) (fun i => hv i)
  cases Nat.lt_or_ge (pnorm x).length (k + 1) with
  | inl hl =>
    have z : coef (pnorm x) k = zeroQ := coef_ge (pnorm x) k (Nat.le_of_lt_succ hl)
    rw [coef_pnorm x k] at z
    exact (hc (num_eq_zero_of _ z)).elim
  | inr hge => exact Nat.le_antisymm up hge

/-- **Lengths add under multiplication.** -/
theorem len_mul (a b : QP) (m n : Nat) (ha : (pnorm a).length = m + 1) (hb : (pnorm b).length = n + 1) :
    (pnorm (pmul a b)).length = n + m + 1 := by
  have ta := top_of_len a m ha
  have tb := top_of_len b n hb
  have pt := pmul_top b n tb.2 a m ta.2
  apply len_of_top _ _ pt.2
  rw [pt.1]
  intro h0
  cases rat_noZD _ _ (zero_eq _ h0) with
  | inl h => exact ta.1 (num_eq_zero_of _ h)
  | inr h => exact tb.1 (num_eq_zero_of _ h)

end PDeg

#print axioms PDeg.len_of_top
#print axioms PDeg.len_mul
