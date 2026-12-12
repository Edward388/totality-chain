/-
  lib/AExp117.lean — T46 shared library (the exponential equation 11^m = 10 · 7^i + 1 has i = 0):
    no_i_ge1     11^m ≠ 10 · 7^(i+1) + 1
                 (7 | 11^m - 1 forces 3 | m by the order table of 11 mod 7; then 11^3 ≡ 1 (mod 19) gives
                  19 | 10 · 7^(i+1), refuted by the table of 10 · 7^r + 1 mod 19 over one period r < 3)
    i_eq0        11^m = 10 · 7^i + 1  ⇒  i = 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AExp311

namespace LibAExp117
open LibMod LibAPowCycle LibAExp311

theorem no_i_ge1 (i m : Nat) (h : 11 ^ m = 10 * 7 ^ (i + 1) + 1) : False := by
  have e7 : 10 * 7 ^ (i + 1) + 1 = 7 * (10 * 7 ^ i) + 1 := by
    show 10 * (7 ^ i * 7) + 1 = _; generalize 7 ^ i = X; lib_nat
  have h1 : md 7 (11 ^ m) = 1 := (md_unique (by decide) (h.trans e7)).1
  obtain ⟨k, hk⟩ := order_of_table (n := 7) (a := 11) (N := 2) (by decide) (by decide) (by decide) m h1
  have h3 : md 3 m = 0 := md_zero_of_dvd (by decide) ⟨k, hk⟩
  have p3 : md 19 (11 ^ 3) = 1 := by rw [md_eq_mod (by decide)]
  have h19 : md 19 (11 ^ m) = 1 := by
    rw [pow_period (by decide) p3 m, h3]; decide
  have p7 : md 19 (7 ^ 3) = 1 := by rw [md_eq_mod (by decide)]
  rw [h, md_affine (by decide), pow_period (by decide) p7 (i + 1), md_eq_mod (by decide),
    md_eq_mod (by decide)] at h19
  have tab : allBelow (fun r => !(Nat.beq ((10 * (7 ^ r % 19) + 1) % 19) 1)) 2 = true := by decide
  have hr := allBelow_spec _ 2 tab (md 3 (i + 1)) (Nat.le_of_lt_succ (md_lt (by decide) (i + 1)))
  change (!(Nat.beq ((10 * (7 ^ (md 3 (i + 1)) % 19) + 1) % 19) 1)) = true at hr
  rw [h19] at hr
  exact absurd hr (by decide)

theorem i_eq0 (i m : Nat) (h : 11 ^ m = 10 * 7 ^ i + 1) : i = 0 := by
  cases i with
  | zero => rfl
  | succ i => exact (no_i_ge1 i m h).elim

end LibAExp117

#print axioms LibAExp117.no_i_ge1
#print axioms LibAExp117.i_eq0
