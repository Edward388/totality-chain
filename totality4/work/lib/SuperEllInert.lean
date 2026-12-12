/-
  lib/SuperEllInert.lean — T46 shared library, cycle 268: Σ_x (x^a + D)^k when gcd(a, q−1) = 1.

  finite field data (LibFFSum), q − 1 = n + 1 (n ≥ 1), gcd(a, n+1) = 1:
    sum_shift_pow   Σ_x f(x^a + D) = Σ_x f(x)
    pow_sum_low     k < q − 1 ⇒ Σ_x (x^a + D)^k = 0
    superell_points n + 1 = 2h ⇒ N(y² = x^a + D) ≡ 0 (mod p)      (general version of CubeShift.sextic_inert, a = 3)
  Lean 4 core only, no axioms.
-/
import lib.PowCount
import lib.PointsMod

namespace LibSuperEll
open DetChain LibRing LibSum LibSemi LibFFSum LibFFPoly LibDist LibPoly LibLegSum

variable {R : Type} [DecidableEq R] (K : CRing R)
variable (hK : NoZD K) (h10 : K.one ≠ K.zero) (els : List R) (hd : Dist els) (hall : ∀ x, x ∈ els) (n : Nat)
  (hlen : els.length = n + 2) (hfer : ∀ x, x ≠ K.zero → pw K x (n + 1) = K.one) (hq : castN K (n + 2) = K.zero)

include hd hall hfer in
theorem sum_shift_pow (hn : 1 ≤ n) (a : Nat) (hc : ∀ d, d ∣ a → d ∣ n + 1 → d = 1) (D : R) (f : R → R) :
    sum (toSemi K) (fun x => f (K.add (pw K x a) D)) els = sum (toSemi K) f els := by
  rw [LibPermPoly.pow_perm K els hd hall n hfer hn a hc (fun y => f (K.add y D))]
  exact LibCubeShift.sum_add_c K els hd hall D f

include hK h10 hd hall hlen hfer hq in
theorem pow_sum_low (hn : 1 ≤ n) (a : Nat) (hc : ∀ d, d ∣ a → d ∣ n + 1 → d = 1) (D : R) (k : Nat) (hk : k < n + 1) :
    sum (toSemi K) (fun x => pw K (K.add (pw K x a) D) k) els = K.zero := by
  rw [sum_shift_pow K els hd hall n hfer hn a hc D (fun y => pw K y k)]
  exact powsum_low K hK h10 els hd hall n hlen hfer hq k hk

include hK h10 hd hall hlen hfer hq in
theorem superell_points (hn1 : 1 ≤ n) (a : Nat) (hc : ∀ d, d ∣ a → d ∣ n + 1 → d = 1) (h : Nat) (hn : n + 1 = 2 * h) (D : R) :
    LibPointsMod.NP K els (fun x => K.add (pw K x a) D) = K.zero := by
  unfold LibPointsMod.NP
  rw [LibSqrtFF.point_count K hK h10 els hd hall n hlen hfer hq h hn]
  apply pow_sum_low K hK h10 els hd hall n hlen hfer hq hn1 a hc D h
  rw [hn]
  cases h with
  | zero => exact absurd hn (fun e => Nat.noConfusion e)
  | succ d => show d + 1 + 1 ≤ 2 * (d + 1); rw [show 2 * (d + 1) = (d + 1 + 1) + d by lib_nat]; exact Nat.le_add_right _ _

end LibSuperEll

#print axioms LibSuperEll.sum_shift_pow
#print axioms LibSuperEll.pow_sum_low
#print axioms LibSuperEll.superell_points
