/-
  hodge/LoDir4.lean — HODGE goal HC-T1c-e4d (onto, lower case, direction error): in the first octant 0 ≤ q ≤ p, for
  every k there is a parameter t with |3t| ≤ 1 whose direction d = r̄·d(t) (hodge/LoDir2) has
    4^k · Im(u d)² ≤ 4 |u|²          (u = p + iq)
  from k halvings of [−1/3, 1/3] (hodge/CircDir, hodge/BisIn): 0 ≤ wq(hi) ≤ (hi − lo)(b(hi + lo) + 2a),
  2^k (hi − lo) = 2/3, |hi + lo| ≤ 2/3, a² + b² = 169|u|², 13(1 + t²) Im(u d) = wq(t), 1 + t² ≥ 1.
  If an end point of [−1/3, 1/3] has wq = 0 it is taken (Im(u d) = 0).
    Le', le_tr, le_mul, le_add, sq_mono      inequalities as nonnegative differences
    ab_norm, bsa_bound, s_bound              the arithmetic
    base_bound                               the statement
  Lean 4 core plus hodge/LoDir2, hodge/BisIn. Proofs by hand.
-/
import hodge.LoDir2
import hodge.BisIn

namespace LoDir4
open Open.HodgeF LibRat Open.RQ P1OctBox QBle Bisect CircDir LoWedge CircIota LoDir1 LoDir2 BisIn LibRing DetChain

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg
local notation "q2" => ratR.add ratR.one ratR.one

/-- x ≤ y. -/
def Le' (x y : Q) : Prop := ratPos.nn (A y (N x))

theorem le_tr (x y z : Q) (h1 : Le' x y) (h2 : Le' y z) : Le' x z := nn_tr z y x h2 h1

theorem le_mul (c x y : Q) (hc : ratPos.nn c) (h : Le' x y) : Le' (M c x) (M c y) := by
  have e : A (M c y) (N (M c x)) = M c (A y (N x)) := by lib_ring
  show ratPos.nn (A (M c y) (N (M c x)))
  rw [e]
  exact ratPos.nn_mul _ _ hc h

theorem le_add (x y x' y' : Q) (h : Le' x y) (h' : Le' x' y') : Le' (A x x') (A y y') := by
  have e : A (A y y') (N (A x x')) = A (A y (N x)) (A y' (N x')) := by lib_ring
  show ratPos.nn (A (A y y') (N (A x x')))
  rw [e]
  exact ratPos.nn_add _ _ h h'

theorem le_of_nn (x y : Q) (h : ratPos.nn y) (e : x = ratR.zero) : Le' x y := by
  show ratPos.nn (A y (N x))
  rw [e]
  have e2 : A y (N ratR.zero) = y := by lib_ring
  rw [e2]
  exact h

/-- **Squares are monotone on nonnegatives.** -/
theorem sq_mono (x y : Q) (hx : ratPos.nn x) (h : Le' x y) : Le' (M x x) (M y y) := by
  have e : A (M y y) (N (M x x)) = M (A y (N x)) (A (A y (N x)) (A x x)) := by lib_ring
  show ratPos.nn (A (M y y) (N (M x x)))
  rw [e]
  exact ratPos.nn_mul _ _ h (ratPos.nn_add _ _ h (ratPos.nn_add _ _ hx hx))

set_option maxHeartbeats 0 in
theorem ab_norm_g {R : Type} (K : CRing R) (p q : R) :
    K.add (K.mul (K.add (K.mul (castN K 12) p) (K.mul (castN K 5) q)) (K.add (K.mul (castN K 12) p) (K.mul (castN K 5) q)))
      (K.mul (K.add (K.mul (castN K 5) p) (K.neg (K.mul (castN K 12) q))) (K.add (K.mul (castN K 5) p) (K.neg (K.mul (castN K 12) q))))
      = K.mul (castN K 169) (K.add (K.mul p p) (K.mul q q)) := by
  lib_ring

theorem ab_norm (p q : Q) :
    A (M (A (M (castN ratR 12) p) (M (castN ratR 5) q)) (A (M (castN ratR 12) p) (M (castN ratR 5) q)))
      (M (A (M (castN ratR 5) p) (N (M (castN ratR 12) q))) (A (M (castN ratR 5) p) (N (M (castN ratR 12) q))))
      = M (castN ratR 169) (nd (p, q)) :=
  ab_norm_g ratR p q

/-- (b s + 2a)² ≤ 2 b² s² + 8 a². -/
theorem bsa_bound (a b s : Q) :
    Le' (M (A (M b s) (M q2 a)) (A (M b s) (M q2 a))) (A (M (castN ratR 2) (M (M b b) (M s s))) (M (castN ratR 8) (M a a))) := by
  have e : A (A (M (castN ratR 2) (M (M b b) (M s s))) (M (castN ratR 8) (M a a))) (N (M (A (M b s) (M q2 a)) (A (M b s) (M q2 a))))
      = M (A (M b s) (N (M q2 a))) (A (M b s) (N (M q2 a))) := by lib_ring
  show ratPos.nn (A (A (M (castN ratR 2) (M (M b b) (M s s))) (M (castN ratR 8) (M a a))) (N (M (A (M b s) (M q2 a)) (A (M b s) (M q2 a)))))
  rw [e]
  exact ratPos.nn_sq _

/-- s² ≤ (2/3)² when −2/3 ≤ s ≤ 2/3, written with c = 1/3. -/
theorem s_bound (s c : Q) (h1 : ratPos.nn (A (M q2 c) (N s))) (h2 : ratPos.nn (A (M q2 c) s)) :
    Le' (M s s) (M (M q2 c) (M q2 c)) := by
  have e : A (M (M q2 c) (M q2 c)) (N (M s s)) = M (A (M q2 c) (N s)) (A (M q2 c) s) := by lib_ring
  show ratPos.nn (A (M (M q2 c) (M q2 c)) (N (M s s)))
  rw [e]
  exact ratPos.nn_mul _ _ h1 h2

theorem one_le_wt2 (t : Q) : Le' ratR.one (M (wt t) (wt t)) := by
  have e : A (M (wt t) (wt t)) (N ratR.one) = A (M q2 (M t t)) (M (M t t) (M t t)) := by
    show A (M (A ratR.one (M t t)) (A ratR.one (M t t))) (N ratR.one) = _
    lib_ring
  show ratPos.nn (A (M (wt t) (wt t)) (N ratR.one))
  rw [e]
  exact ratPos.nn_add _ _ (ratPos.nn_mul _ _ (ratPos.nn_add _ _ LoDir1.one_nn LoDir1.one_nn) (ratPos.nn_sq t))
    (ratPos.nn_sq _)

end LoDir4

#print axioms LoDir4.le_tr
#print axioms LoDir4.le_mul
#print axioms LoDir4.le_add
#print axioms LoDir4.le_of_nn
#print axioms LoDir4.sq_mono
#print axioms LoDir4.ab_norm_g
#print axioms LoDir4.ab_norm
#print axioms LoDir4.bsa_bound
#print axioms LoDir4.s_bound
#print axioms LoDir4.one_le_wt2
