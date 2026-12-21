/-
  lib/CubeShift.lean — T46 shared library, cycle 242: translation and cube substitution.

  Finite field data (LibFFSum: els distinct and exhaustive, nonzero x satisfies x^(n+1) = 1):
    sum_add_c        Σ_x f(x + c) = Σ_x f(x)
    sum_cube_D       3e = (n+1)t + 1 (q ≡ 2 mod 3) ⇒ Σ_x f(x³ + D) = Σ_x f(x)
    sextic_inert     and n + 1 = 2h ⇒ Σ_x (x³ + D)^h = 0      (y² = x³ + D is supersingular for q ≡ 2 mod 3)
  (General version of agent1 lang/CMEisen.sum_shift (+1, ℤ/p) and InertOdd3.)
  Lean 4 core only, no axioms.
-/
import lib.PowInv

namespace LibCubeShift
open DetChain LibRing LibSum LibSemi LibFFSum LibDist LibFFPoly LibPoly LibLegSum

variable {R : Type} [DecidableEq R] (K : CRing R)
variable (hK : NoZD K) (h10 : K.one ≠ K.zero) (els : List R) (hd : Dist els) (hall : ∀ x, x ∈ els) (n : Nat)
  (hlen : els.length = n + 2) (hfer : ∀ x, x ≠ K.zero → pw K x (n + 1) = K.one) (hq : castN K (n + 2) = K.zero)

include hd hall in
theorem sum_add_c (c : R) (f : R → R) : sum (toSemi K) (fun x => f (K.add x c)) els = sum (toSemi K) f els :=
  reindex_bij (toSemi K) els (fun z => onehot_dist_K K z els hd (hall z)) (fun x => K.add x c) (fun x => K.add x (K.neg c))
    (fun x => by lib_ring) (fun x => by lib_ring) f

include hd hall hfer in
theorem sum_cube_D (e t : Nat) (hae : 3 * e = (n + 1) * t + 1) (D : R) (f : R → R) :
    sum (toSemi K) (fun x => f (K.add (pw K x 3) D)) els = sum (toSemi K) f els := by
  rw [LibPowInv.sum_pow K n hfer els hd hall 3 e t hae (fun y => f (K.add y D))]
  exact sum_add_c K els hd hall D f

include hK h10 hd hall hlen hfer hq in
/-- **q ≡ 2 (mod 3):** Σ_x (x³ + D)^h = 0. -/
theorem sextic_inert (e t h : Nat) (hae : 3 * e = (n + 1) * t + 1) (hn : n + 1 = 2 * h) (D : R) :
    sum (toSemi K) (fun x => pw K (K.add (pw K x 3) D) h) els = K.zero := by
  rw [sum_cube_D K els hd hall n hfer e t hae D (fun y => pw K y h)]
  apply powsum_low K hK h10 els hd hall n hlen hfer hq
  rw [hn]
  cases h with
  | zero => exact absurd hn (fun e => Nat.noConfusion e)
  | succ h' =>
    show h' + 1 + 1 ≤ 2 * (h' + 1)
    rw [show 2 * (h' + 1) = (h' + 1 + 1) + h' by lib_nat]; exact Nat.le_add_right _ _

end LibCubeShift

#print axioms LibCubeShift.sum_add_c
#print axioms LibCubeShift.sum_cube_D
#print axioms LibCubeShift.sextic_inert
