/-
  lib/AExp115.lean — T46 shared library (the exponential equation 11^n = 2 · 5^k + 1 has n ≤ 1):
    no_k_ge2      11^n ≠ 2 · 5^(k+2) + 1
                  (25 | 11^n - 1 forces 5 | n by the order table of 11 mod 25; then 11^5 ≡ 1 (mod 3221) gives
                   3221 | 2 · 5^(k+2), refuted by the table of 2 · 5^r + 1 mod 3221 over one period r < 1610)
    n_le1         11^n = 2 · 5^k + 1  ⇒  n ≤ 1   (only solution (n, k) = (1, 1))
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AExp311

namespace LibAExp115
open LibMod LibAPowCycle LibAExp311

set_option maxRecDepth 20000 in
theorem no_k_ge2 (k n : Nat) (h : 11 ^ n = 2 * 5 ^ (k + 2) + 1) : False := by
  have e2 : 2 * 5 ^ (k + 2) + 1 = 25 * (2 * 5 ^ k) + 1 := by
    rw [pow_add_n, show 5 ^ 2 = 25 from rfl]; generalize 5 ^ k = X; lib_nat
  have h1 : md 25 (11 ^ n) = 1 := (md_unique (by decide) (h.trans e2)).1
  have h5 : 5 ∣ n := order_of_table (N := 4) (by decide) (by decide) (by decide) n h1
  have h50 : md 5 n = 0 := md_zero_of_dvd (by decide) h5
  have p5 : md 3221 (11 ^ 5) = 1 := by rw [md_eq_mod (by decide)]
  have h3221 : md 3221 (11 ^ n) = 1 := by
    rw [pow_period (by decide) p5 n, h50]; decide
  have p1610 : md 3221 (5 ^ 1610) = 1 := by rw [md_eq_mod (by decide), pm_spec (by decide)]; decide
  rw [h, md_affine (by decide), pow_period (by decide) p1610 (k + 2), md_eq_mod (by decide),
    md_eq_mod (by decide)] at h3221
  rw [pm_spec (by decide)] at h3221
  have tab : allBelow (fun r => !(Nat.beq ((2 * pm 5 3221 r + 1) % 3221) 1)) 1609 = true := by decide
  have hr := allBelow_spec _ 1609 tab (md 1610 (k + 2)) (Nat.le_of_lt_succ (md_lt (by decide) (k + 2)))
  change (!(Nat.beq ((2 * pm 5 3221 (md 1610 (k + 2)) + 1) % 3221) 1)) = true at hr
  rw [h3221] at hr
  exact absurd hr (by decide)

theorem n_le1 (n k : Nat) (h : 11 ^ n = 2 * 5 ^ k + 1) : n ≤ 1 := by
  cases n with
  | zero => exact Nat.zero_le 1
  | succ n => cases n with
    | zero => exact Nat.le_refl 1
    | succ n =>
      have h0 : md 121 (11 ^ (n + 2)) = 0 :=
        md_zero_of_dvd (by decide) ⟨11 ^ n, by rw [pow_add_n, show 11 ^ 2 = 121 from rfl, Nat.mul_comm]⟩
      cases k with
      | zero => rw [h] at h0; exact absurd h0 (by decide)
      | succ k => cases k with
        | zero => rw [h] at h0; exact absurd h0 (by decide)
        | succ k => exact (no_k_ge2 k (n + 2) h).elim

end LibAExp115

#print axioms LibAExp115.no_k_ge2
#print axioms LibAExp115.n_le1
