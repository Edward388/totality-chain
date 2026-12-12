/-
  lib/AExp73.lean — T46 shared library (the exponential equation 7^m = 6 · 3^t + 1 has t = 0):
    no_t_ge1     7^m ≠ 6 · 3^(t+1) + 1
                 (9 | 7^m - 1 forces 3 | m by the order table of 7 mod 9; then 7^3 ≡ 1 (mod 19) gives
                  19 | 6 · 3^(t+1), refuted by the table of 6 · 3^r + 1 mod 19 over one period r < 18)
    t_eq0        7^m = 6 · 3^t + 1  ⇒  t = 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AExp311

namespace LibAExp73
open LibMod LibAPowCycle LibAExp311

theorem no_t_ge1 (t m : Nat) (h : 7 ^ m = 6 * 3 ^ (t + 1) + 1) : False := by
  have e9 : 6 * 3 ^ (t + 1) + 1 = 9 * (2 * 3 ^ t) + 1 := by
    show 6 * (3 ^ t * 3) + 1 = _; generalize 3 ^ t = X; lib_nat
  have h1 : md 9 (7 ^ m) = 1 := (md_unique (by decide) (h.trans e9)).1
  obtain ⟨k, hk⟩ := order_of_table (n := 9) (a := 7) (N := 2) (by decide) (by decide) (by decide) m h1
  have h3 : md 3 m = 0 := md_zero_of_dvd (by decide) ⟨k, hk⟩
  have p3 : md 19 (7 ^ 3) = 1 := by rw [md_eq_mod (by decide)]
  have h19 : md 19 (7 ^ m) = 1 := by
    rw [pow_period (by decide) p3 m, h3]; decide
  have p18 : md 19 (3 ^ 18) = 1 := by rw [md_eq_mod (by decide)]
  rw [h, md_affine (by decide), pow_period (by decide) p18 (t + 1), md_eq_mod (by decide),
    md_eq_mod (by decide)] at h19
  have tab : allBelow (fun r => !(Nat.beq ((6 * (3 ^ r % 19) + 1) % 19) 1)) 17 = true := by decide
  have hr := allBelow_spec _ 17 tab (md 18 (t + 1)) (Nat.le_of_lt_succ (md_lt (by decide) (t + 1)))
  change (!(Nat.beq ((6 * (3 ^ (md 18 (t + 1)) % 19) + 1) % 19) 1)) = true at hr
  rw [h19] at hr
  exact absurd hr (by decide)

theorem t_eq0 (t m : Nat) (h : 7 ^ m = 6 * 3 ^ t + 1) : t = 0 := by
  cases t with
  | zero => rfl
  | succ t => exact (no_t_ge1 t m h).elim

end LibAExp73

#print axioms LibAExp73.no_t_ge1
#print axioms LibAExp73.t_eq0
