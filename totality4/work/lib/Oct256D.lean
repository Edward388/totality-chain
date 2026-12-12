/-
  lib/Oct256D.lean — T46 shared library: the 256a split count when (−1/p) = 1.

    neg_sum         Σ_x G(−x) = Σ_x G(x)
    cubic_pm        (−1/p) = 1 ⇒ Σ_x ((x³ − 4x² + 2x)/p) = Σ_x ((x³ + 4x² + 2x)/p)
    curve256_one4   (−1/p) = 1 ⇒ Σ_t #{y⁸ = t(1−t)³} = Σ_t #{y⁴ = t(1−t)³} + 2·Σ_x ((x³ + 4x² + 2x)/p)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Oct256C

namespace LibOct256D
open DetChain LibRing LibSum LibSemi LibMod LibZp LibEulerCrit LibLeg LibLegSum LibSqrt LibOct256C

variable (m : Nat) (hp : Prime1 (k m))

theorem neg_sum (G : ZN (k m) → Int) :
    sum ZK (fun x => G ((znR (k m)).neg x)) (allZN m) = sum ZK G (allZN m) :=
  reindex_bij ZK _ (onehot_allZN m ZK) (fun x => (znR (k m)).neg x) (fun x => (znR (k m)).neg x)
    (fun x => by show (znR (k m)).neg ((znR (k m)).neg x) = x; lib_ring)
    (fun x => by show (znR (k m)).neg ((znR (k m)).neg x) = x; lib_ring) G

include hp

theorem cubic_pm (h1 : leg m ((znR (k m)).neg (znR (k m)).one) = 1) :
    sum ZK (fun x => leg m ((znR (k m)).mul x ((znR (k m)).add (sub (znR (k m)) ((znR (k m)).mul x x)
          ((znR (k m)).mul ((znR (k m)).add ((znR (k m)).add (znR (k m)).one (znR (k m)).one) ((znR (k m)).add (znR (k m)).one (znR (k m)).one)) x))
          ((znR (k m)).add (znR (k m)).one (znR (k m)).one)))) (allZN m)
    = sum ZK (fun x => leg m ((znR (k m)).mul x ((znR (k m)).add ((znR (k m)).add ((znR (k m)).mul x x)
          ((znR (k m)).mul ((znR (k m)).add ((znR (k m)).add (znR (k m)).one (znR (k m)).one) ((znR (k m)).add (znR (k m)).one (znR (k m)).one)) x))
          ((znR (k m)).add (znR (k m)).one (znR (k m)).one)))) (allZN m) := by
  let F := znR (k m)
  let two := F.add F.one F.one
  let G : ZN (k m) → Int := fun x => leg m (F.mul x (F.add (F.add (F.mul x x) (F.mul (F.add two two) x)) two))
  refine (sum_ext ZK _ (fun x => G (F.neg x)) (fun x => ?_) _).trans (neg_sum m G)
  show leg m (F.mul x (F.add (sub F (F.mul x x) (F.mul (F.add two two) x)) two))
    = leg m (F.mul (F.neg x) (F.add (F.add (F.mul (F.neg x) (F.neg x)) (F.mul (F.add two two) (F.neg x))) two))
  rw [show F.mul (F.neg x) (F.add (F.add (F.mul (F.neg x) (F.neg x)) (F.mul (F.add two two) (F.neg x))) two)
      = F.mul (F.neg F.one) (F.mul x (F.add (sub F (F.mul x x) (F.mul (F.add two two) x)) two)) by lib_ring,
    leg_mul m hp (F.neg F.one), h1]
  show _ = (1 : Int) * _; lib_int

theorem curve256_one4 (h1 : leg m ((znR (k m)).neg (znR (k m)).one) = 1) :
    sum ZK (fun t => sum ZK (fun y => indK ZK (decide (q4 m ((znR (k m)).mul y y) = (znR (k m)).mul t
        ((znR (k m)).mul ((znR (k m)).mul (sub (znR (k m)) (znR (k m)).one t) (sub (znR (k m)) (znR (k m)).one t)) (sub (znR (k m)) (znR (k m)).one t))))) (allZN m)) (allZN m)
    = sum ZK (fun t => sum ZK (fun y => indK ZK (decide (q4 m y = (znR (k m)).mul t
        ((znR (k m)).mul ((znR (k m)).mul (sub (znR (k m)) (znR (k m)).one t) (sub (znR (k m)) (znR (k m)).one t)) (sub (znR (k m)) (znR (k m)).one t))))) (allZN m)) (allZN m)
      + 2 * sum ZK (fun x => leg m ((znR (k m)).mul x ((znR (k m)).add ((znR (k m)).add ((znR (k m)).mul x x)
          ((znR (k m)).mul ((znR (k m)).add ((znR (k m)).add (znR (k m)).one (znR (k m)).one) ((znR (k m)).add (znR (k m)).one (znR (k m)).one)) x))
          ((znR (k m)).add (znR (k m)).one (znR (k m)).one)))) (allZN m) := by
  rw [curve256 m hp, cubic_pm m hp h1]
  generalize sum ZK _ (allZN m) = A
  generalize sum ZK _ (allZN m) = B
  lib_int

end LibOct256D

#print axioms LibOct256D.neg_sum
#print axioms LibOct256D.cubic_pm
#print axioms LibOct256D.curve256_one4
