/-
  lib/acc/AccEwLowWt.lean — T46 shared library, P vs NP cell 4 (A3-EW), attack A5b: an explicit hitting set for
  exact low F_2-degree functions. lw ell d lists the ell-bit words of Hamming weight at most d (built by the first
  bit: a 0 keeps the budget, a 1 spends one).
    lw, lw_all, lw_len          the list, its words have ell bits, |lw ell d| ≤ (ell + 1)^d
    lowwt_hit                   DegB ell d f and f true somewhere on ell bits ⇒ f true on some word of lw ell d
  So nonzero functions of degree D have a hitting set of size (ell+1)^D: quasi-polynomial for D = polylog ell, and at
  least 2^ell once D ≥ ell (the linear regime, AccEwBlow). The remaining step toward HitTarget for ACC0[p] is that
  the circuit is only approximated by a degree-D polynomial, so the hitting set must also avoid the approximation
  errors (attack A5d).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccEwViola

namespace LibAccEwLowWt
open LibAccEwSplit LibAccEwHit LibAccEwAvg LibAccEwSZ LibAccEwParam

/-- ell-bit words of weight at most d. -/
def lw : Nat → Nat → List (List Bool)
  | 0, _ => [[]]
  | ell + 1, 0 => consL false (lw ell 0)
  | ell + 1, d + 1 => consL false (lw ell (d + 1)) ++ consL true (lw ell d)

theorem lw_all : ∀ ell d, AllLen ell (lw ell d)
  | 0, _ => ⟨rfl, trivial⟩
  | ell + 1, 0 => all_consL false ell _ (lw_all ell 0)
  | ell + 1, d + 1 => all_app _ _ _ (all_consL false ell _ (lw_all ell (d + 1))) (all_consL true ell _ (lw_all ell d))

theorem lw_len : ∀ ell d, (lw ell d).length ≤ (ell + 1) ^ d
  | 0, d => one_le_pow 1 (Nat.le_refl 1) d
  | ell + 1, 0 => by
    show (consL false (lw ell 0)).length ≤ 1
    rw [len_consL]; exact lw_len ell 0
  | ell + 1, d + 1 => by
    show (consL false (lw ell (d + 1)) ++ consL true (lw ell d)).length ≤ (ell + 2) ^ (d + 1)
    rw [LibAccCodeCost.len_app, len_consL, len_consL]
    have h1 := lw_len ell (d + 1)
    have h2 := lw_len ell d
    have h3 : (ell + 1) ^ (d + 1) + (ell + 1) ^ d ≤ (ell + 2) ^ (d + 1) := by
      have e : (ell + 1) ^ (d + 1) + (ell + 1) ^ d = (ell + 1) ^ d * (ell + 2) := by
        show (ell + 1) ^ d * (ell + 1) + (ell + 1) ^ d = (ell + 1) ^ d * (ell + 2)
        generalize (ell + 1) ^ d = A; lib_nat
      rw [e]
      exact Nat.mul_le_mul_right _ (pow_le_base (Nat.le_succ (ell + 1)) d)
    exact Nat.le_trans (Nat.add_le_add h1 h2) h3

theorem any_or_l (a b : Bool) (h : a = true) : (a || b) = true := by rw [h]; rfl
theorem any_or_r (a b : Bool) (h : b = true) : (a || b) = true := by rw [h]; cases a <;> rfl

/-- **Low-weight words hit every nonzero function of degree at most d.** -/
theorem lowwt_hit : ∀ (ell d : Nat) (f : List Bool → Bool), DegB ell d f → anyB f (cube ell) = true →
    anyB f (lw ell d) = true
  | 0, _, _, _, ha => ha
  | ell + 1, 0, f, ⟨h0, hz⟩, ha => by
    show anyB f (consL false (lw ell 0)) = true
    rw [any_cons]
    cases hA : anyB (sh false f) (cube ell) with
    | true => exact lowwt_hit ell 0 (sh false f) h0 hA
    | false =>
      have e := dx_zero_ext f ell hz
      have hB : anyB (sh true f) (cube ell) = true := by
        cases any_split f ell ha with
        | inl h => rw [hA] at h; exact Bool.noConfusion h
        | inr h => exact h
      have := any_ext _ _ ell e hB
      rw [hA] at this; exact Bool.noConfusion this
  | ell + 1, d + 1, f, hd, ha => by
    show anyB f (consL false (lw ell (d + 1)) ++ consL true (lw ell d)) = true
    rw [any_app, any_cons, any_cons]
    cases hA : anyB (sh false f) (cube ell) with
    | true => exact any_or_l _ _ (lowwt_hit ell (d + 1) (sh false f) hd.1 hA)
    | false =>
      have hB : anyB (sh true f) (cube ell) = true := by
        cases any_split f ell ha with
        | inl h => rw [hA] at h; exact Bool.noConfusion h
        | inr h => exact h
      have e := dx_ext_r f ell (zero_of_any _ ell hA)
      have hd' : DegB ell d (sh true f) := deg_ext ell d _ _ e hd.2
      exact any_or_r _ _ (lowwt_hit ell d (sh true f) hd' hB)

end LibAccEwLowWt

#print axioms LibAccEwLowWt.lw_all
#print axioms LibAccEwLowWt.lw_len
#print axioms LibAccEwLowWt.any_or_l
#print axioms LibAccEwLowWt.any_or_r
#print axioms LibAccEwLowWt.lowwt_hit
