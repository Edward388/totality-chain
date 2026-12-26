/-
  bsd/CMLegSum.lean — BSD cell BB-1 (analytic continuation, path (3) CM curves), step BB-1b: for y² = x³ − x over
  𝔽_p, p = 2m + 3 prime with p ≡ 3 (mod 4) (m + 1 = 2j + 1 odd):
      Σ_x ((x³ − x)/p) = 0            (x ↦ −x changes the sign of x³ − x and (−1/p) = −1)
      #{(x, y) ∈ 𝔽_p² : y² = x³ − x} = p,
  so a_p(E32) = 0 for the inert primes, in the finite-field form of lib/SqrtCount (the bridge to stmt/bsdf/Curve.ap
  is step BB-1c).
    neg_one_ne_zero, pw_neg_one_odd, leg_neg_one, fcm_neg, int_eq_zero_of_eq_neg, cm_leg_sum, cm_count
  Lean 4 core plus lib/SqrtCount, lib/Wilson. Proofs by hand.
-/
import lib.SqrtCount
import lib.Wilson

namespace CMLegSum
open DetChain LibRing LibSum LibSemi LibMod LibZp LibEulerCrit LibLeg LibLegSum LibSqrt

variable (m : Nat)

/-- x³ − x in 𝔽_p. -/
def fcm (x : ZN (k m)) : ZN (k m) := (znR (k m)).add (pw (znR (k m)) x 3) ((znR (k m)).neg x)

theorem neg_one_ne_zero : (znR (k m)).neg (znR (k m)).one ≠ (znR (k m)).zero := by
  intro h
  have h1 : (znR (k m)).one = (znR (k m)).zero := by
    have e : (znR (k m)).one = (znR (k m)).neg ((znR (k m)).neg (znR (k m)).one) := by lib_ring
    rw [e, h]; lib_ring
  apply neg_one_ne m
  rw [h, h1]

theorem pw_neg_one_odd (j : Nat) :
    pw (znR (k m)) ((znR (k m)).neg (znR (k m)).one) (2 * j + 1) = (znR (k m)).neg (znR (k m)).one := by
  show (znR (k m)).mul (pw (znR (k m)) ((znR (k m)).neg (znR (k m)).one) (2 * j)) ((znR (k m)).neg (znR (k m)).one) = _
  rw [LibWilson.pw_neg_one_even]
  lib_ring

theorem leg_neg_one (j : Nat) (hm : m + 1 = 2 * j + 1) : leg m ((znR (k m)).neg (znR (k m)).one) = -1 :=
  leg_neg m (neg_one_ne_zero m) (by rw [hm]; exact pw_neg_one_odd m j)

theorem fcm_neg (x : ZN (k m)) :
    fcm m ((znR (k m)).neg x) = (znR (k m)).mul ((znR (k m)).neg (znR (k m)).one) (fcm m x) := by
  unfold fcm
  show (znR (k m)).add ((znR (k m)).mul ((znR (k m)).mul ((znR (k m)).mul (znR (k m)).one ((znR (k m)).neg x))
      ((znR (k m)).neg x)) ((znR (k m)).neg x)) ((znR (k m)).neg ((znR (k m)).neg x))
    = (znR (k m)).mul ((znR (k m)).neg (znR (k m)).one) ((znR (k m)).add ((znR (k m)).mul ((znR (k m)).mul
      ((znR (k m)).mul (znR (k m)).one x) x) x) ((znR (k m)).neg x))
  lib_ring

theorem int_eq_zero_of_eq_neg (s : Int) (h : s = -s) : s = 0 := by
  cases s with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ n => exact Int.noConfusion h
  | negSucc n => exact Int.noConfusion h

variable (hp : Prime1 (k m))

include hp in
/-- **Σ_x ((x³ − x)/p) = 0 for p ≡ 3 (mod 4).** -/
theorem cm_leg_sum (j : Nat) (hm : m + 1 = 2 * j + 1) :
    sum ZK (fun x => leg m (fcm m x)) (allZN m) = 0 := by
  apply int_eq_zero_of_eq_neg
  have r := reindex_bij ZK (allZN m) (onehot_allZN m ZK) (znR (k m)).neg (znR (k m)).neg
    (fun x => by show (znR (k m)).neg ((znR (k m)).neg x) = x; lib_ring)
    (fun x => by show (znR (k m)).neg ((znR (k m)).neg x) = x; lib_ring) (fun x => leg m (fcm m x))
  have e : ∀ x, leg m (fcm m ((znR (k m)).neg x)) = LibInt.intR.neg (leg m (fcm m x)) := by
    intro x
    rw [fcm_neg, leg_mul m hp, leg_neg_one m j hm]
    show -1 * leg m (fcm m x) = -(leg m (fcm m x))
    lib_int
  have e2 : sum ZK (fun x => leg m (fcm m ((znR (k m)).neg x))) (allZN m)
      = -(sum ZK (fun x => leg m (fcm m x)) (allZN m)) := by
    rw [sum_ext ZK _ _ e, sum_neg LibInt.intR (fun x => leg m (fcm m x)) (allZN m)]
    rfl
  exact r.symm.trans e2

include hp in
/-- **#{(x, y) : y² = x³ − x} = p for p ≡ 3 (mod 4).** -/
theorem cm_count (j : Nat) (hm : m + 1 = 2 * j + 1) :
    sum ZK (fun x => sum ZK (fun y => indK ZK (decide ((znR (k m)).mul y y = fcm m x))) (allZN m)) (allZN m)
      = (allZN m).length := by
  rw [point_count m hp (fcm m), cm_leg_sum m hp j hm]
  show Int.ofNat (allZN m).length + 0 = Int.ofNat (allZN m).length
  lib_int

end CMLegSum

#print axioms CMLegSum.fcm
#print axioms CMLegSum.neg_one_ne_zero
#print axioms CMLegSum.pw_neg_one_odd
#print axioms CMLegSum.leg_neg_one
#print axioms CMLegSum.fcm_neg
#print axioms CMLegSum.int_eq_zero_of_eq_neg
#print axioms CMLegSum.cm_leg_sum
#print axioms CMLegSum.cm_count
