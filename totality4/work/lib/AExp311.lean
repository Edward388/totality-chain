/-
  lib/AExp311.lean — T46 shared library (the exponential equation 3^m = 2 · 11^s + 1 has s ≤ 2):
    md_affine      md n (c x + d) = md n (c (md n x) + d)
    no_s_ge3       3^m ≠ 2 · 11^(s+3) + 1
                   (11^3 | 3^m - 1 forces 55 | m by the order table of 3 mod 1331; then 3^11 ≡ 1 (mod 23) gives
                    23 | 2 · 11^(s+3), refuted by the table of 2 · 11^r + 1 mod 23 over one period r < 22)
    s_le2          3^m = 2 · 11^s + 1  ⇒  s ≤ 2   (solutions: (m, s) = (1, 0), (5, 2))
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.APowCycle

namespace LibAExp311
open LibMod LibAPowCycle

theorem md_affine {n : Nat} (hn : 0 < n) (c x d : Nat) : md n (c * x + d) = md n (c * md n x + d) := by
  rw [← md_add_l hn (c * x) d, ← md_mul_r hn c x, md_add_l hn]

theorem no_s_ge3 (s m : Nat) (h : 3 ^ m = 2 * 11 ^ (s + 3) + 1) : False := by
  have e3 : 2 * 11 ^ (s + 3) + 1 = 1331 * (2 * 11 ^ s) + 1 := by
    rw [pow_add_n, show 11 ^ 3 = 1331 from rfl]; generalize 11 ^ s = X; lib_nat
  have h1 : md 1331 (3 ^ m) = 1 := (md_unique (by decide) (h.trans e3)).1
  obtain ⟨k, hk⟩ := ord3_1331 m h1
  have h11 : md 11 m = 0 := md_zero_of_dvd (by decide) ⟨5 * k, by rw [hk]; lib_nat⟩
  have p11 : md 23 (3 ^ 11) = 1 := by rw [md_eq_mod (by decide)]
  have h23 : md 23 (3 ^ m) = 1 := by
    rw [pow_period (by decide) p11 m, h11]; decide
  have p22 : md 23 (11 ^ 22) = 1 := by rw [md_eq_mod (by decide)]
  rw [h, md_affine (by decide), pow_period (by decide) p22 (s + 3), md_eq_mod (by decide),
    md_eq_mod (by decide)] at h23
  have tab : allBelow (fun r => !(Nat.beq ((2 * (11 ^ r % 23) + 1) % 23) 1)) 21 = true := by decide
  have hr := allBelow_spec _ 21 tab (md 22 (s + 3)) (Nat.le_of_lt_succ (md_lt (by decide) (s + 3)))
  change (!(Nat.beq ((2 * (11 ^ (md 22 (s + 3)) % 23) + 1) % 23) 1)) = true at hr
  rw [h23] at hr
  exact absurd hr (by decide)

theorem s_le2 (s m : Nat) (h : 3 ^ m = 2 * 11 ^ s + 1) : s ≤ 2 := by
  cases s with
  | zero => exact Nat.zero_le 2
  | succ s => cases s with
    | zero => exact Nat.succ_le_succ (Nat.zero_le 1)
    | succ s => cases s with
      | zero => exact Nat.le_refl 2
      | succ s => exact (no_s_ge3 s m h).elim

end LibAExp311

#print axioms LibAExp311.md_affine
#print axioms LibAExp311.no_s_ge3
#print axioms LibAExp311.s_le2
