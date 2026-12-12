/-
  bsd/ModLink.lean — T39 (goal G289e-5, piece c): the core `%` (fast in rfl tables) agrees with the axiom-free
  remainder of lib/ModN, so table facts about n % p become divisibility facts:
    mod_eq_md     0 < p ⇒ n % p = md p n           (hodge/ModHand: add_mul_mod', mod_lt'),
    dvd_of_mod    n % p = 0 ⇒ p ∣ n,      mod_of_dvd   p ∣ n ⇒ n % p = 0,
    mod_spec      n = p·(dv p n) + n % p.
  (Core Nat.mod_add_div depends on propext; Nat.mod_lt does not.)
  Lean 4 core plus lib/ModN, hodge/ModHand.
-/
import lib.ModN
import hodge.ModHand

namespace ModLink

theorem mod_eq_md (p : Nat) (hp : 0 < p) (n : Nat) : n % p = LibMod.md p n := by
  have e : n = LibMod.md p n + LibMod.dv p n * p := by
    have h := LibMod.spec p n
    rw [show LibMod.md p n + LibMod.dv p n * p = p * LibMod.dv p n + LibMod.md p n by lib_nat]
    exact h
  calc n % p = (LibMod.md p n + LibMod.dv p n * p) % p := congrArg (· % p) e
    _ = LibMod.md p n % p := ModHand.add_mul_mod' _ _ hp _
    _ = LibMod.md p n := ModHand.mod_lt' _ _ (LibMod.md_lt hp n)

theorem dvd_of_mod (p : Nat) (hp : 0 < p) (n : Nat) (h : n % p = 0) : p ∣ n :=
  LibMod.dvd_of_md_zero ((mod_eq_md p hp n).symm.trans h)

theorem mod_of_dvd (p : Nat) (hp : 0 < p) (n : Nat) (h : p ∣ n) : n % p = 0 :=
  (mod_eq_md p hp n).trans (LibMod.md_zero_of_dvd hp h)

theorem mod_spec (p : Nat) (hp : 0 < p) (n : Nat) : n = p * LibMod.dv p n + n % p := by
  rw [mod_eq_md p hp n]; exact LibMod.spec p n

end ModLink

#print axioms ModLink.mod_eq_md
#print axioms ModLink.dvd_of_mod
#print axioms ModLink.mod_of_dvd
#print axioms ModLink.mod_spec
