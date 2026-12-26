/-
  bsd/JacMoment.lean — T39 goal BB-1f-2c (Jacobsthal's second moment): for p = 2m + 3 prime and the Jacobsthal sum
  phi(n) = sum_x ((x (x^2 + n))/p) of bsd/JacTwist,
      sum_n phi(n)^2 = p (p - 1)(1 + (-1/p))                                                          (moment)
  Expand phi(n)^2 = sum_{x,y} (x/p)(y/p)(((n + x^2)(n + y^2))/p) (pt, phi_sq), move the n-sum inside (sum_swap), use
  sum_n (((n + A)(n + B))/p) = -1 + p [A = B] (bsd/JacPair.pair2), sum_y (y/p) = 0 and the diagonal sums of
  bsd/JacRoots (inner_x, diag_sum).
    T, pt, phi_sq, inner_x, moment
  Lean 4 core plus bsd/JacTwist, bsd/JacRoots. Proofs by hand.
-/
import bsd.JacTwist
import bsd.JacRoots

namespace JacMoment
open DetChain LibRing LibSum LibSemi LibMod LibZp LibEulerCrit LibLeg LibLegSum LibSqrt LibQuadSum JacTwist

/-- The summand (x/p)(y/p)(((n + x^2)(n + y^2))/p). -/
def T (m : Nat) (n x y : ZN (k m)) : Int :=
  ZK.mul (ZK.mul (leg m x) (leg m y))
    (leg m ((znR (k m)).mul ((znR (k m)).add n ((znR (k m)).mul x x)) ((znR (k m)).add n ((znR (k m)).mul y y))))

theorem pt (m : Nat) (hp : Prime1 (k m)) (n x y : ZN (k m)) :
    ZK.mul (leg m ((znR (k m)).mul x ((znR (k m)).add ((znR (k m)).mul x x) n))) (leg m ((znR (k m)).mul y ((znR (k m)).add ((znR (k m)).mul y y) n)))
      = T m n x y := by
  unfold T
  rw [show (znR (k m)).add n ((znR (k m)).mul x x) = (znR (k m)).add ((znR (k m)).mul x x) n by lib_ring,
    show (znR (k m)).add n ((znR (k m)).mul y y) = (znR (k m)).add ((znR (k m)).mul y y) n by lib_ring,
    leg_mul m hp x ((znR (k m)).add ((znR (k m)).mul x x) n), leg_mul m hp y ((znR (k m)).add ((znR (k m)).mul y y) n),
    leg_mul m hp ((znR (k m)).add ((znR (k m)).mul x x) n) ((znR (k m)).add ((znR (k m)).mul y y) n)]
  generalize leg m x = a
  generalize leg m y = b
  generalize leg m ((znR (k m)).add ((znR (k m)).mul x x) n) = c
  generalize leg m ((znR (k m)).add ((znR (k m)).mul y y) n) = d
  show a * c * (b * d) = a * b * (c * d)
  lib_int

theorem phi_sq (m : Nat) (hp : Prime1 (k m)) (n : ZN (k m)) :
    ZK.mul (phi m n) (phi m n) = sum ZK (fun x => sum ZK (fun y => T m n x y) (allZN m)) (allZN m) := by
  unfold phi
  rw [sum_mul_sum]
  exact sum_ext ZK _ _ (fun x => sum_ext ZK _ _ (fun y => pt m hp n x y) _) _

theorem inner_x (m : Nat) (hp : Prime1 (k m)) (x : ZN (k m)) :
    sum ZK (fun y => ZK.mul (ZK.mul (leg m x) (leg m y))
        (ZK.add (-1) (ZK.mul (Int.ofNat (k m + 1)) (indK ZK (decide ((znR (k m)).mul x x = (znR (k m)).mul y y)))))) (allZN m)
      = ZK.mul (Int.ofNat (k m + 1)) (ZK.mul (leg m x) (ZK.add (leg m x) (leg m ((znR (k m)).neg x)))) := by
  have pt2 : ∀ y, ZK.mul (ZK.mul (leg m x) (leg m y))
        (ZK.add (-1) (ZK.mul (Int.ofNat (k m + 1)) (indK ZK (decide ((znR (k m)).mul x x = (znR (k m)).mul y y)))))
      = ZK.add (ZK.mul (ZK.mul (-1) (leg m x)) (leg m y))
          (ZK.mul (ZK.mul (Int.ofNat (k m + 1)) (leg m x)) (ZK.mul (indK ZK (decide ((znR (k m)).mul y y = (znR (k m)).mul x x))) (leg m y))) := by
    intro y
    have hi : indK ZK (decide ((znR (k m)).mul x x = (znR (k m)).mul y y)) = indK ZK (decide ((znR (k m)).mul y y = (znR (k m)).mul x x)) := by
      by_cases h : (znR (k m)).mul x x = (znR (k m)).mul y y
      · rw [decide_eq_true h, decide_eq_true h.symm]
      · rw [decide_eq_false h, decide_eq_false (fun e => h e.symm)]
    rw [hi]
    generalize indK ZK (decide ((znR (k m)).mul y y = (znR (k m)).mul x x)) = i
    generalize leg m x = a
    generalize leg m y = b
    generalize Int.ofNat (k m + 1) = P
    show a * b * (-1 + P * i) = -1 * a * b + P * a * (i * b)
    lib_int
  rw [sum_ext ZK _ _ pt2, sum_add, ← mul_sum, ← mul_sum, leg_sum_zero m hp, JacRoots.root_sum m hp x]
  generalize leg m x = a
  generalize leg m ((znR (k m)).neg x) = c
  generalize Int.ofNat (k m + 1) = P
  show -1 * a * 0 + P * a * (a + c) = P * (a * (a + c))
  lib_int

/-- **Jacobsthal's second moment: sum_n phi(n)^2 = p (p - 1)(1 + (-1/p)).** -/
theorem moment (m : Nat) (hp : Prime1 (k m)) :
    sum ZK (fun n => ZK.mul (phi m n) (phi m n)) (allZN m)
      = ZK.mul (Int.ofNat (k m + 1)) (ZK.mul (Int.ofNat (k m)) (ZK.add 1 (leg m ((znR (k m)).neg (znR (k m)).one)))) := by
  rw [sum_ext ZK _ _ (phi_sq m hp)]
  rw [sum_swap ZK (fun n x => sum ZK (fun y => T m n x y) (allZN m)) (allZN m) (allZN m)]
  rw [sum_ext ZK _ _ (fun x => sum_swap ZK (fun n y => T m n x y) (allZN m) (allZN m))]
  have e : ∀ x y, sum ZK (fun n => T m n x y) (allZN m)
      = ZK.mul (ZK.mul (leg m x) (leg m y))
          (ZK.add (-1) (ZK.mul (Int.ofNat (k m + 1)) (indK ZK (decide ((znR (k m)).mul x x = (znR (k m)).mul y y))))) := by
    intro x y
    unfold T
    rw [← mul_sum, JacPair.pair2 m hp]
  rw [sum_ext ZK _ _ (fun x => sum_ext ZK _ _ (fun y => e x y) (allZN m))]
  rw [sum_ext ZK _ _ (inner_x m hp), ← mul_sum, JacRoots.diag_sum m hp]

end JacMoment

#print axioms JacMoment.T
#print axioms JacMoment.pt
#print axioms JacMoment.phi_sq
#print axioms JacMoment.inner_x
#print axioms JacMoment.moment
