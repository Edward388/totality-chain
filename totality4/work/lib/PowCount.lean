/-
  lib/PowCount.lean — T46 shared library, cycle 267: number of a-th roots when gcd(a, q−1) = 1.

  Finite-field data (LibFFSum), q − 1 = n + 1 (n ≥ 1), gcd(a, n+1) = 1:
    root_count     for all c: Σ_y [y^a = c] = 1
    curve_count    for all f: Σ_x Σ_y [y^a = f(x)] = q·1 = 0          (e.g. y³ = f(x), q ≡ 2 mod 3)
  Lean 4 core only, no axioms.
-/
import lib.PermPoly

namespace LibPowCount
open DetChain LibRing LibSum LibSemi LibFFSum LibFFPoly LibDist LibPoly LibLegSum

variable {R : Type} [DecidableEq R] (K : CRing R)
variable (els : List R) (hd : Dist els) (hall : ∀ x, x ∈ els) (n : Nat)
  (hlen : els.length = n + 2) (hfer : ∀ x, x ≠ K.zero → pw K x (n + 1) = K.one) (hq : castN K (n + 2) = K.zero)

include hd hall hfer in
theorem root_count (hn : 1 ≤ n) (a : Nat) (hc : ∀ d, d ∣ a → d ∣ n + 1 → d = 1) (c : R) :
    sum (toSemi K) (fun y => indK (toSemi K) (decide (pw K y a = c))) els = K.one := by
  rw [LibPermPoly.pow_perm K els hd hall n hfer hn a hc (fun z => indK (toSemi K) (decide (z = c)))]
  exact onehot_dist_K K c els hd (hall c)

include hd hall hlen hfer hq in
theorem curve_count (hn : 1 ≤ n) (a : Nat) (hc : ∀ d, d ∣ a → d ∣ n + 1 → d = 1) (f : R → R) :
    sum (toSemi K) (fun x => sum (toSemi K) (fun y => indK (toSemi K) (decide (pw K y a = f x))) els) els = K.zero := by
  rw [sum_ext (toSemi K) _ (fun _ => K.one) (fun x => root_count K els hd hall n hfer hn a hc (f x))]
  exact powsum_zero_k K els n hlen hq

end LibPowCount

#print axioms LibPowCount.root_count
#print axioms LibPowCount.curve_count
