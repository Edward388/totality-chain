/-
  bsd/JacRoots.lean — T39 goal BB-1f-2b (the diagonal of Jacobsthal's second moment): for p = 2m + 3 prime and
  x in F_p,
      sum_y (y/p) [y^2 = x^2] = (x/p) + (-x/p)                                                        (root_sum)
      sum_x (x/p)((x/p) + (-x/p)) = (p - 1)(1 + (-1/p))                                               (diag_sum)
  (y^2 = x^2 iff y = x or y = -x, two distinct roots for x /= 0; (x/p)^2 = 1 for x /= 0, (-x/p) = (-1/p)(x/p)).
    sq_eq_cases, ind_split, root_sum, sq_leg, diag_sum
  Lean 4 core plus bsd/JacPair. Proofs by hand.
-/
import bsd.JacPair

namespace JacRoots
open DetChain LibRing LibSum LibSemi LibMod LibZp LibEulerCrit LibLeg LibLegSum LibSqrt LibQuadSum

/-- **y y = x x implies y = x or y = -x.** -/
theorem sq_eq_cases (m : Nat) (hp : Prime1 (k m)) (x y : ZN (k m)) (h : (znR (k m)).mul y y = (znR (k m)).mul x x) :
    y = x ∨ y = (znR (k m)).neg x := by
  have e : (znR (k m)).mul ((znR (k m)).add y ((znR (k m)).neg x)) ((znR (k m)).add y x) = (znR (k m)).zero := by
    have t : (znR (k m)).mul ((znR (k m)).add y ((znR (k m)).neg x)) ((znR (k m)).add y x)
        = (znR (k m)).add ((znR (k m)).mul y y) ((znR (k m)).neg ((znR (k m)).mul x x)) := by lib_ring
    rw [t, h]
    lib_ring
  cases zp_noZD (k m) hp _ _ e with
  | inl e1 =>
    apply Or.inl
    have t : y = (znR (k m)).add ((znR (k m)).add y ((znR (k m)).neg x)) x := by lib_ring
    rw [t, e1]
    lib_ring
  | inr e1 =>
    apply Or.inr
    have t : y = (znR (k m)).add ((znR (k m)).add y x) ((znR (k m)).neg x) := by lib_ring
    rw [t, e1]
    lib_ring

/-- **x /= 0 implies x /= -x.** -/
theorem ne_neg (m : Nat) (hp : Prime1 (k m)) (x : ZN (k m)) (hx : x ≠ (znR (k m)).zero) : x ≠ (znR (k m)).neg x := by
  intro e
  have t : (znR (k m)).mul ((znR (k m)).add (znR (k m)).one (znR (k m)).one) x = (znR (k m)).zero := by
    have t2 : (znR (k m)).mul ((znR (k m)).add (znR (k m)).one (znR (k m)).one) x = (znR (k m)).add x x := by lib_ring
    rw [t2, show (znR (k m)).add x x = (znR (k m)).add x ((znR (k m)).neg x) from congrArg ((znR (k m)).add x) e]
    lib_ring
  cases zp_noZD (k m) hp _ _ t with
  | inl e1 => exact two_ne m e1
  | inr e1 => exact hx e1

/-- **For x /= 0: [y^2 = x^2] = [y = x] + [y = -x].** -/
theorem ind_split (m : Nat) (hp : Prime1 (k m)) (x : ZN (k m)) (hx : x ≠ (znR (k m)).zero) (y : ZN (k m)) :
    indK ZK (decide ((znR (k m)).mul y y = (znR (k m)).mul x x))
      = ZK.add (indK ZK (decide (y = x))) (indK ZK (decide (y = (znR (k m)).neg x))) := by
  by_cases h1 : y = x
  · have h2 : ¬ (y = (znR (k m)).neg x) := fun e => ne_neg m hp x hx (h1.symm.trans e)
    have h3 : (znR (k m)).mul y y = (znR (k m)).mul x x := by rw [h1]
    rw [decide_eq_true h1, decide_eq_false h2, decide_eq_true h3]
    rfl
  · by_cases h2 : y = (znR (k m)).neg x
    · have h3 : (znR (k m)).mul y y = (znR (k m)).mul x x := by rw [h2]; lib_ring
      rw [decide_eq_false h1, decide_eq_true h2, decide_eq_true h3]
      rfl
    · have h3 : ¬ ((znR (k m)).mul y y = (znR (k m)).mul x x) := fun e => by
        cases sq_eq_cases m hp x y e with
        | inl e1 => exact h1 e1
        | inr e1 => exact h2 e1
      rw [decide_eq_false h1, decide_eq_false h2, decide_eq_false h3]
      rfl

/-- **sum_y (y/p) [y^2 = x^2] = (x/p) + (-x/p).** -/
theorem root_sum (m : Nat) (hp : Prime1 (k m)) (x : ZN (k m)) :
    sum ZK (fun y => ZK.mul (indK ZK (decide ((znR (k m)).mul y y = (znR (k m)).mul x x))) (leg m y)) (allZN m)
      = ZK.add (leg m x) (leg m ((znR (k m)).neg x)) := by
  by_cases hx : x = (znR (k m)).zero
  · have hn : (znR (k m)).neg x = (znR (k m)).zero := by rw [hx]; lib_ring
    rw [hn, hx, leg_zero]
    have pt : ∀ y, ZK.mul (indK ZK (decide ((znR (k m)).mul y y = (znR (k m)).mul (znR (k m)).zero (znR (k m)).zero))) (leg m y)
        = ZK.zero := by
      intro y
      by_cases hy : y = (znR (k m)).zero
      · rw [hy, leg_zero]
        exact mul_zero' ZK _
      · have h3 : ¬ ((znR (k m)).mul y y = (znR (k m)).mul (znR (k m)).zero (znR (k m)).zero) := fun e => by
          have e' : (znR (k m)).mul y y = (znR (k m)).zero := by rw [e]; lib_ring
          cases zp_noZD (k m) hp _ _ e' with
          | inl e1 => exact hy e1
          | inr e1 => exact hy e1
        rw [decide_eq_false h3]
        exact ZK.zero_mul _
    exact (sum_ext ZK _ _ pt (allZN m)).trans ((sum_zero ZK (allZN m)).trans rfl)
  · have pt : ∀ y, ZK.mul (indK ZK (decide ((znR (k m)).mul y y = (znR (k m)).mul x x))) (leg m y)
        = ZK.add (ZK.mul (indK ZK (decide (y = x))) (leg m y)) (ZK.mul (indK ZK (decide (y = (znR (k m)).neg x))) (leg m y)) := by
      intro y
      rw [ind_split m hp x hx y]
      generalize indK ZK (decide (y = x)) = i1
      generalize indK ZK (decide (y = (znR (k m)).neg x)) = i2
      generalize leg m y = l
      show (i1 + i2) * l = i1 * l + i2 * l
      lib_int
    rw [sum_ext ZK _ _ pt]
    rw [sum_add, pickK ZK (allZN m) x (onehot_allZN m ZK x) (leg m),
      pickK ZK (allZN m) ((znR (k m)).neg x) (onehot_allZN m ZK ((znR (k m)).neg x)) (leg m)]

/-- **(x/p)((x/p) + (-x/p)) = (1 + (-1/p)) - (1 + (-1/p)) [x = 0].** -/
theorem sq_leg (m : Nat) (hp : Prime1 (k m)) (x : ZN (k m)) :
    ZK.mul (leg m x) (ZK.add (leg m x) (leg m ((znR (k m)).neg x)))
      = ZK.add (ZK.add 1 (leg m ((znR (k m)).neg (znR (k m)).one)))
          (ZK.mul (-1) (ZK.mul (indK ZK (decide (x = (znR (k m)).zero))) (ZK.add 1 (leg m ((znR (k m)).neg (znR (k m)).one))))) := by
  have en : (znR (k m)).neg x = (znR (k m)).mul ((znR (k m)).neg (znR (k m)).one) x := by lib_ring
  rw [en, leg_mul m hp]
  by_cases hx : x = (znR (k m)).zero
  · rw [decide_eq_true hx, hx, leg_zero]
    show (0 : Int) * (0 + leg m ((znR (k m)).neg (znR (k m)).one) * 0) = (1 + leg m ((znR (k m)).neg (znR (k m)).one)) + -1 * (1 * (1 + leg m ((znR (k m)).neg (znR (k m)).one)))
    generalize leg m ((znR (k m)).neg (znR (k m)).one) = c
    lib_int
  · rw [decide_eq_false hx]
    have s := leg_sq m hp x hx
    rw [leg_mul m hp] at s
    show leg m x * (leg m x + leg m ((znR (k m)).neg (znR (k m)).one) * leg m x) = (1 + leg m ((znR (k m)).neg (znR (k m)).one)) + -1 * (0 * (1 + leg m ((znR (k m)).neg (znR (k m)).one)))
    revert s
    generalize leg m x = a
    generalize leg m ((znR (k m)).neg (znR (k m)).one) = c
    intro s
    have t : a * (a + c * a) = (a * a) * (1 + c) := by lib_int
    rw [t, s]
    lib_int

/-- **sum_x (x/p)((x/p) + (-x/p)) = (p - 1)(1 + (-1/p)).** -/
theorem diag_sum (m : Nat) (hp : Prime1 (k m)) :
    sum ZK (fun x => ZK.mul (leg m x) (ZK.add (leg m x) (leg m ((znR (k m)).neg x)))) (allZN m)
      = ZK.mul (Int.ofNat (k m)) (ZK.add 1 (leg m ((znR (k m)).neg (znR (k m)).one))) := by
  rw [sum_ext ZK _ _ (sq_leg m hp), sum_add, ← mul_sum,
    sum_ext ZK _ _ (fun x => ZK.mul_comm (indK ZK (decide (x = (znR (k m)).zero))) (ZK.add 1 (leg m ((znR (k m)).neg (znR (k m)).one)))),
    ← mul_sum, LibSqrt.cnt_eq]
  have h1 : sum ZK (fun _ => ZK.add 1 (leg m ((znR (k m)).neg (znR (k m)).one))) (allZN m)
      = ZK.mul (Int.ofNat (allZN m).length) (ZK.add 1 (leg m ((znR (k m)).neg (znR (k m)).one))) := by
    generalize ZK.add 1 (leg m ((znR (k m)).neg (znR (k m)).one)) = c
    generalize allZN m = l
    induction l with
    | nil => show (0 : Int) = 0 * c; lib_int
    | cons a l ih =>
      show c + sum ZK (fun _ => c) l = Int.ofNat (l.length + 1) * c
      rw [ih]
      show c + Int.ofNat l.length * c = (Int.ofNat l.length + 1) * c
      generalize Int.ofNat l.length = z
      lib_int
  rw [h1, LibJac.len_allZN m]
  show (Int.ofNat (k m) + 1) * (1 + leg m ((znR (k m)).neg (znR (k m)).one)) + -1 * ((1 + leg m ((znR (k m)).neg (znR (k m)).one)) * 1)
    = Int.ofNat (k m) * (1 + leg m ((znR (k m)).neg (znR (k m)).one))
  generalize leg m ((znR (k m)).neg (znR (k m)).one) = c
  generalize Int.ofNat (k m) = z
  lib_int

end JacRoots

#print axioms JacRoots.sq_eq_cases
#print axioms JacRoots.ne_neg
#print axioms JacRoots.ind_split
#print axioms JacRoots.root_sum
#print axioms JacRoots.sq_leg
#print axioms JacRoots.diag_sum
