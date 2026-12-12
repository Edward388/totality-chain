/-
  hodge/FamInvariant.lean — T41 cycle 837 (goal G547): an invariant of the μ_q-orbit families. For m = q·k and any
  t (no unit condition needed), every entry of the twisted orbit t·[a + ik (i < q)] reduces mod k to (t·a) mod k:
    ((t·(a + ik)) mod qk) mod k = (t·a) mod k.
  So every unit twist of QFam(q, k, a) / QFamHalf(q, k, a) has q entries in one residue class mod k. The residual
  seeds [1, 16, 25, 38, 40] (m = 48) and [2, 10, 50, 54, 64] (m = 72) have at most 2 entries in any class mod 12, 16
  (resp. 18, 24) (rfl), hence are not twists of the length-5 family members (q = 4 / q = 3 at these m).
  (a2_seed: no add-and-subtract relation with |T| ≤ 6 at m = 48, |T| ≤ 5 at m = 72.)

  Lean 4 core plus hodge/ModHand (add_mul_mod'), hodge/GcdHand (div_mod), lib/Semi.
    mod_mod_dvd   (x mod qk) mod k = x mod k
    orbit_class   the invariant
-/
import hodge.GcdHand

namespace FamInvariant
open GcdHand ModHand

theorem mod_mod_dvd (q k x : Nat) (hq : 0 < q) (hk : 0 < k) : (x % (q * k)) % k = x % k := by
  have ⟨p, hp⟩ := div_mod (q * k) (Nat.mul_pos hq hk) (x + 1) x (Nat.lt_succ_self x)
  have e : x = x % (q * k) + (p * q) * k := by
    have t : x % (q * k) + q * k * p = x % (q * k) + (p * q) * k := by lib_nat
    exact hp.trans t
  conv => rhs; rw [e]
  rw [add_mul_mod' _ _ hk]

theorem orbit_class (q k a t i : Nat) (hq : 0 < q) (hk : 0 < k) :
    ((t * (a + i * k)) % (q * k)) % k = (t * a) % k := by
  rw [mod_mod_dvd q k _ hq hk, show t * (a + i * k) = t * a + (t * i) * k by lib_nat, add_mul_mod' _ _ hk]

def classCount (k r : Nat) : List Nat → Nat
  | [] => 0
  | x :: l => (if Nat.beq (x % k) r then 1 else 0) + classCount k r l

def maxClass (k : Nat) (l : List Nat) : Nat := ((List.range k).map (fun r => classCount k r l)).foldl Nat.max 0

theorem seed48_12 : maxClass 12 [1, 16, 25, 38, 40] = 2 := rfl
theorem seed48_16 : maxClass 16 [1, 16, 25, 38, 40] = 1 := rfl
theorem seed72_18 : maxClass 18 [2, 10, 50, 54, 64] = 2 := rfl
theorem seed72_24 : maxClass 24 [2, 10, 50, 54, 64] = 2 := rfl

end FamInvariant

#print axioms FamInvariant.mod_mod_dvd
#print axioms FamInvariant.orbit_class
#print axioms FamInvariant.seed48_12
#print axioms FamInvariant.seed48_16
#print axioms FamInvariant.seed72_18
#print axioms FamInvariant.seed72_24
