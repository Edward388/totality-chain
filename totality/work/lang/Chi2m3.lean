/-
  lang/Chi2m3 — T48, cycle 826 (input r for step S2 of 256a at p ≡ 3 mod 8): **−2 is a square at p ≡ 3 (mod 8)**,
  in the QChar setting p = 2m + 3:
    chi_two_3   p = 8k + 3 ⇒ χ(2) = −1          (TwoSupp.two_8m3, bridged as in Chi2.chi_two_5)
    chi_m2_3    p = 8k + 3 ⇒ χ(−2) = 1          (χ(−1) = −1: Chi2.chi_m1_odd)
    sqrt_m2     p = 8k + 3 ⇒ ∃ r, r² + 2 = 0     (JacobClass.square_of) — the r of lang/Fp2S
  Lean 4 core only, proofs by hand (lib_nat, lib_ring), no axioms.
-/
import lang.Chi2
import lang.JacobClass

namespace Chi2m3

open FTAChain ZMod YMChain FiniteRecChain QChar SqCount

variable (m : Nat) (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1)

include hpr in
/-- p = 8k + 3: χ(2) = −1. -/
theorem chi_two_3 (k : Nat) (hp : 2 * m + 1 + 1 + 1 = 8 * k + 3) : chi m ((K m).add (K m).one (K m).one) = -1 := by
  have h2 : (K m).add (K m).one (K m).one ≠ (K m).zero := GaussSplit.two_ne_zero (2 * m)
  apply chi_neg_of m _ h2
  intro hq
  obtain ⟨z, hz⟩ := (NthPow.nth_crit (2 * m + 1) hpr 2 (m + 1) (by lib_nat) _ h2).mpr hq
  have hz' : (ring (2 * m + 1 + 1)).mul (mk (2 * m + 1 + 1) z.val) (mk (2 * m + 1 + 1) z.val) = mk (2 * m + 1 + 1) 2 := by
    rw [mk_val, Inf3mod8.two_eq, ← hz]; show _ = (K m).mul ((K m).mul (K m).one z) z; lib_ring
  have hsq := Inf3mod8.sq_rem (2 * m + 1) z.val hz'
  exact absurd hsq (fun hh => TwoSupp.two_8m3 k (by
      have e : (k + k) + ((k + k) + 1) + ((k + k) + ((k + k) + 1)) + 1 = 2 * m + 1 + 1 + 1 := by rw [hp]; lib_nat
      rw [e]; exact ⟨⟨2 * m + 1, rfl⟩, hpr⟩)
    ⟨z.val, by
      have e : (k + k) + ((k + k) + 1) + ((k + k) + ((k + k) + 1)) + 1 = 2 * m + 1 + 1 + 1 := by rw [hp]; lib_nat
      rw [e]; exact hh⟩)

include hpr in
/-- **χ(−2) = 1 at p ≡ 3 (mod 8).** -/
theorem chi_m2_3 (k : Nat) (hp : 2 * m + 1 + 1 + 1 = 8 * k + 3) : chi m ((K m).neg ((K m).add (K m).one (K m).one)) = 1 := by
  rw [show (K m).neg ((K m).add (K m).one (K m).one) = (K m).mul ((K m).neg (K m).one) ((K m).add (K m).one (K m).one) by lib_ring,
    chi_mul m hpr]
  have hA : 2 * (m + 1) = 2 * (2 * (2 * k) + 1) :=
    (show 2 * (m + 1) = 2 * m + 1 + 1 by lib_nat).trans
      ((Nat.succ.inj (hp.trans (show 8 * k + 3 = 8 * k + 1 + 1 + 1 from rfl))).trans (by lib_nat))
  have hm : m + 1 = 2 * (2 * k) + 1 := Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ 1) hA
  rw [chi_m1_odd m _ hm, chi_two_3 m hpr k hp]
  rfl

include hpr in
/-- **a square root of −2 at p ≡ 3 (mod 8)**, in the form r² + 2 = 0 used by lang/Fp2S. -/
theorem sqrt_m2 (k : Nat) (hp : 2 * m + 1 + 1 + 1 = 8 * k + 3) :
    ∃ r : Zp (2 * m + 1 + 1), (K m).add ((K m).mul r r) ((K m).add (K m).one (K m).one) = (K m).zero := by
  obtain ⟨t, _, ht⟩ := JacobClass.square_of m hpr _ (chi_m2_3 m hpr k hp)
  refine ⟨t, ?_⟩
  rw [show (K m).mul t t = (ring (2 * m + 1 + 1)).mul t t from rfl, ht]
  lib_ring

end Chi2m3

#print axioms Chi2m3.chi_two_3
#print axioms Chi2m3.chi_m2_3
#print axioms Chi2m3.sqrt_m2
