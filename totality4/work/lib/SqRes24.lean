/-
  lib/SqRes24.lean — T46 shared library, cycle 261: residues of squares (mod 8, 24).

    md_div        d ∣ m ⇒ md d (md m x) = md d x
    sq_mod_red    md m (x²) = md m ((md m x)²)
    odd_sq8       x odd ⇒ x² ≡ 1 (mod 8)
    sq24          x coprime to 2 and 3 (md 2 x = 1, md 3 x ≠ 0) ⇒ x² ≡ 1 (mod 24)
  (Common computation for agent1 lang/Inf*mod24 (sq_mod24, pow8 …); the rest is a finite check by decide.)
  Lean 4 core only, no axioms.
-/
import lib.ModN

namespace LibSqRes24
open LibMod

theorem md_div {d m : Nat} (hd : 0 < d) (hdm : d ∣ m) (x : Nat) : md d (md m x) = md d x := by
  obtain ⟨k, hk⟩ := hdm
  conv => rhs; rw [spec m x]
  rw [hk, show d * k * dv (d * k) x + md (d * k) x = md (d * k) x + d * (k * dv (d * k) x) by lib_nat, md_add_mul hd]

theorem sq_mod_red {m : Nat} (hm : 0 < m) (x : Nat) : md m (x * x) = md m (md m x * md m x) := md_mul hm x x

set_option maxRecDepth 20000 in
theorem odd_sq8 (x : Nat) (hx : md 2 x = 1) : md 8 (x * x) = 1 := by
  have hr := md_lt (show 0 < 8 by decide) x
  have h2 : md 2 (md 8 x) = 1 := by rw [md_div (by decide) ⟨4, rfl⟩]; exact hx
  rw [sq_mod_red (by decide)]
  generalize md 8 x = r at hr h2
  have : ∀ r, r < 8 → md 2 r = 1 → md 8 (r * r) = 1 := by decide
  exact this r hr h2

set_option maxRecDepth 20000 in
theorem sq24 (x : Nat) (h2 : md 2 x = 1) (h3 : md 3 x ≠ 0) : md 24 (x * x) = 1 := by
  have hr := md_lt (show 0 < 24 by decide) x
  have e2 : md 2 (md 24 x) = 1 := by rw [md_div (by decide) ⟨12, rfl⟩]; exact h2
  have e3 : md 3 (md 24 x) ≠ 0 := by rw [md_div (by decide) ⟨8, rfl⟩]; exact h3
  rw [sq_mod_red (by decide)]
  generalize md 24 x = r at hr e2 e3
  have : ∀ r, r < 24 → md 2 r = 1 → md 3 r ≠ 0 → md 24 (r * r) = 1 := by decide
  exact this r hr e2 e3

end LibSqRes24

#print axioms LibSqRes24.md_div
#print axioms LibSqRes24.odd_sq8
#print axioms LibSqRes24.sq24

#print axioms LibSqRes24.sq_mod_red
