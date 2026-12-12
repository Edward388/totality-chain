/-
  lib/AExp313.lean — T46 shared library (the exponential equation 3^m = 2 · 13^s + 1 has s ≤ 1):
    no_s_ge2      3^m ≠ 2 · 13^(s+2) + 1
                  (13^2 | 3^m - 1 forces 39 | m by the order table of 3 mod 169; then 3^39 ≡ 1 (mod 313) gives
                   313 | 2 · 13^(s+2), refuted by the table of 2 · 13^r + 1 mod 313 over one period r < 156)
    s_le1         3^m = 2 · 13^s + 1  ⇒  s ≤ 1   (solutions (m, s) = (1, 0), (3, 1))
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AExp311

namespace LibAExp313
open LibMod LibAPowCycle LibAExp311

set_option maxRecDepth 20000 in
theorem no_s_ge2 (s m : Nat) (h : 3 ^ m = 2 * 13 ^ (s + 2) + 1) : False := by
  have e2 : 2 * 13 ^ (s + 2) + 1 = 169 * (2 * 13 ^ s) + 1 := by
    rw [pow_add_n, show 13 ^ 2 = 169 from rfl]; generalize 13 ^ s = X; lib_nat
  have h1 : md 169 (3 ^ m) = 1 := (md_unique (by decide) (h.trans e2)).1
  have h39 : 39 ∣ m := order_of_table (N := 38) (by decide) (by decide) (by decide) m h1
  have h390 : md 39 m = 0 := md_zero_of_dvd (by decide) h39
  have p39 : md 313 (3 ^ 39) = 1 := by rw [md_eq_mod (by decide)]
  have h313 : md 313 (3 ^ m) = 1 := by
    rw [pow_period (by decide) p39 m, h390]; decide
  have p156 : md 313 (13 ^ 156) = 1 := by rw [md_eq_mod (by decide), pm_spec (by decide)]; decide
  rw [h, md_affine (by decide), pow_period (by decide) p156 (s + 2), md_eq_mod (by decide),
    md_eq_mod (by decide), pm_spec (by decide)] at h313
  have tab : allBelow (fun r => !(Nat.beq ((2 * pm 13 313 r + 1) % 313) 1)) 155 = true := by decide
  have hr := allBelow_spec _ 155 tab (md 156 (s + 2)) (Nat.le_of_lt_succ (md_lt (by decide) (s + 2)))
  change (!(Nat.beq ((2 * pm 13 313 (md 156 (s + 2)) + 1) % 313) 1)) = true at hr
  rw [h313] at hr
  exact absurd hr (by decide)

theorem s_le1 (s m : Nat) (h : 3 ^ m = 2 * 13 ^ s + 1) : s ≤ 1 := by
  cases s with
  | zero => exact Nat.zero_le 1
  | succ s => cases s with
    | zero => exact Nat.le_refl 1
    | succ s => exact (no_s_ge2 s m h).elim

end LibAExp313

#print axioms LibAExp313.no_s_ge2
#print axioms LibAExp313.s_le1
