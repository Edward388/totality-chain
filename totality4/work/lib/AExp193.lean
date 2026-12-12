/-
  lib/AExp193.lean — T46 shared library (the exponential equation 19^n = 18 · 3^u + 1 has u = 0):
    no_u_ge1     19^n ≠ 18 · 3^(u+1) + 1
                 (27 | 19^n - 1 forces 3 | n by the order table of 19 mod 27; then 19^3 ≡ 1 (mod 127) gives
                  127 | 18 · 3^(u+1), refuted by the table of 18 · 3^r + 1 mod 127 over one period r < 126)
    u_eq0        19^n = 18 · 3^u + 1  ⇒  u = 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AExp311

namespace LibAExp193
open LibMod LibAPowCycle LibAExp311

set_option maxRecDepth 20000 in
theorem no_u_ge1 (u n : Nat) (h : 19 ^ n = 18 * 3 ^ (u + 1) + 1) : False := by
  have e27 : 18 * 3 ^ (u + 1) + 1 = 27 * (2 * 3 ^ u) + 1 := by
    show 18 * (3 ^ u * 3) + 1 = _; generalize 3 ^ u = X; lib_nat
  have h1 : md 27 (19 ^ n) = 1 := (md_unique (by decide) (h.trans e27)).1
  obtain ⟨k, hk⟩ := order_of_table (n := 27) (a := 19) (N := 2) (by decide) (by decide) (by decide) n h1
  have h3 : md 3 n = 0 := md_zero_of_dvd (by decide) ⟨k, hk⟩
  have p3 : md 127 (19 ^ 3) = 1 := by rw [md_eq_mod (by decide)]
  have h127 : md 127 (19 ^ n) = 1 := by
    rw [pow_period (by decide) p3 n, h3]; decide
  have p126 : md 127 (3 ^ 126) = 1 := by rw [md_eq_mod (by decide)]
  rw [h, md_affine (by decide), pow_period (by decide) p126 (u + 1), md_eq_mod (by decide),
    md_eq_mod (by decide)] at h127
  have tab : allBelow (fun r => !(Nat.beq ((18 * (3 ^ r % 127) + 1) % 127) 1)) 125 = true := by decide
  have hr := allBelow_spec _ 125 tab (md 126 (u + 1)) (Nat.le_of_lt_succ (md_lt (by decide) (u + 1)))
  change (!(Nat.beq ((18 * (3 ^ (md 126 (u + 1)) % 127) + 1) % 127) 1)) = true at hr
  rw [h127] at hr
  exact absurd hr (by decide)

theorem u_eq0 (u n : Nat) (h : 19 ^ n = 18 * 3 ^ u + 1) : u = 0 := by
  cases u with
  | zero => rfl
  | succ u => exact (no_u_ge1 u n h).elim

end LibAExp193

#print axioms LibAExp193.no_u_ge1
#print axioms LibAExp193.u_eq0
