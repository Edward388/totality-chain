/-
  hodge/UpLoNorm.lean — HODGE goal HC-T1c-f2c (xv) (upper/lower pairs, the norm of the lower line): for the lower
  chart line loL q' m = [2m conj q' : D] with s2 = |q'|^2 <= m^2 and 0 <= m <= 1, the value D = 2 s2 + 2 - 2m lies in
  [0, 2] and |w|^2 = 4 m^2 s2 + D^2 <= 8. With |[1 : q]|^2 <= 2 this gives F >= |W|^2 / 8 for the squared angle.
    d_nn, d_le2      0 <= D <= 2
    w_le8            4 m^2 s2 + D^2 <= 8
  Lean 4 core plus hodge/UpLoW, lib/RatField. Proofs by hand.
-/
import hodge.UpLoW
import lib.RatField

namespace UpLoNorm
open Open.HodgeF LibRat Open.RQ P1OctMap LibRing UpLoW

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

variable (c d m : Q) (hm0 : ratPos.nn m) (hm1 : ratPos.nn (A ratR.one (N m)))
  (hs : ratPos.nn (A (M m m) (N (A (M c c) (M d d)))))

include hm1 in
/-- **D >= 0.** -/
theorem d_nn : ratPos.nn (dl c d m) := by
  have e : dl c d m = A (A (A (M c c) (M d d)) (A (M c c) (M d d))) (A (A ratR.one (N m)) (A ratR.one (N m))) := by
    show A (A (A (A (M c c) (M d d)) (A (M c c) (M d d))) (A ratR.one ratR.one)) (N (A m m)) = _
    lib_ring
  rw [e]
  have h2 : ratPos.nn (A (M c c) (M d d)) := ratPos.nn_add _ _ (ratPos.nn_sq c) (ratPos.nn_sq d)
  exact ratPos.nn_add _ _ (ratPos.nn_add _ _ h2 h2) (ratPos.nn_add _ _ hm1 hm1)

include hm0 hm1 hs in
/-- **D <= 2.** -/
theorem d_le2 : ratPos.nn (A (A ratR.one ratR.one) (N (dl c d m))) := by
  have e : A (A ratR.one ratR.one) (N (dl c d m))
      = A (A (M m (A ratR.one (N m))) (A (M m m) (N (A (M c c) (M d d)))))
          (A (M m (A ratR.one (N m))) (A (M m m) (N (A (M c c) (M d d))))) := by
    show A (A ratR.one ratR.one)
      (N (A (A (A (A (M c c) (M d d)) (A (M c c) (M d d))) (A ratR.one ratR.one)) (N (A m m)))) = _
    lib_ring
  rw [e]
  have h := ratPos.nn_add _ _ (ratPos.nn_mul _ _ hm0 hm1) hs
  exact ratPos.nn_add _ _ h h

include hm0 hm1 hs in
/-- **The squared length of the lower line is at most 8.** -/
theorem w_le8 :
    ratPos.nn (A (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one)))
      (N (A (M (M (A m m) (A m m)) (A (M c c) (M d d))) (M (dl c d m) (dl c d m))))) := by
  have hD := d_nn c d m hm1
  have h2D := d_le2 c d m hm0 hm1 hs
  have h1m : ratPos.nn (A ratR.one (N (M m m))) := by
    have e : A ratR.one (N (M m m)) = A (A ratR.one (N m)) (M m (A ratR.one (N m))) := by lib_ring
    rw [e]
    exact ratPos.nn_add _ _ hm1 (ratPos.nn_mul _ _ hm0 hm1)
  have hmm : ratPos.nn (M m m) := ratPos.nn_sq m
  have h14 : ratPos.nn (A ratR.one (N (M (M m m) (M m m)))) := by
    have e : A ratR.one (N (M (M m m) (M m m))) = A (A ratR.one (N (M m m))) (M (M m m) (A ratR.one (N (M m m)))) := by
      lib_ring
    rw [e]
    exact ratPos.nn_add _ _ h1m (ratPos.nn_mul _ _ hmm h1m)
  generalize dl c d m = D at hD h2D ⊢
  have e : A (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one)))
        (N (A (M (M (A m m) (A m m)) (A (M c c) (M d d))) (M D D)))
      = A (A (M (A (A ratR.one ratR.one) (A ratR.one ratR.one))
            (A (A ratR.one (N (M (M m m) (M m m)))) (M (M m m) (A (M m m) (N (A (M c c) (M d d)))))))
          (M D (A (A ratR.one ratR.one) (N D))))
        (M (A ratR.one ratR.one) (A (A ratR.one ratR.one) (N D))) := by lib_ring
  rw [e]
  have h4 : ratPos.nn (A (A ratR.one ratR.one) (A ratR.one ratR.one)) :=
    ratPos.nn_add _ _ (ratPos.nn_add _ _ ex_one_nn ex_one_nn) (ratPos.nn_add _ _ ex_one_nn ex_one_nn)
  exact ratPos.nn_add _ _
    (ratPos.nn_add _ _ (ratPos.nn_mul _ _ h4 (ratPos.nn_add _ _ h14 (ratPos.nn_mul _ _ hmm hs)))
      (ratPos.nn_mul _ _ hD h2D))
    (ratPos.nn_mul _ _ (ratPos.nn_add _ _ ex_one_nn ex_one_nn) h2D)

end UpLoNorm

#print axioms UpLoNorm.d_nn
#print axioms UpLoNorm.d_le2
#print axioms UpLoNorm.w_le8
