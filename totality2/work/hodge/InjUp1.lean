/-
  hodge/InjUp1.lean — HODGE goal HC-T1c-f1 (uniform injectivity, upper faces, first piece): the points of the
  upper faces are constant pairs [1 : q]; an angle bound δ between two of them in the limit gives the bound 2δ at
  one index (take η = δ), and for [1 : q], [1 : q'] the angle clause at f reads
    2 |q' − q|^2 <= f^2 (1 + |q|^2)(1 + |q'|^2),
  so close lines give close chart values q, q' (the chart is an exact inverse on the upper faces).
    ang_cst      AngleLe between constant pairs  ⇒  AngleLeN at δ + δ
    one_mul_g, mul_one_g    (1, 0) is a unit of ℚ(i)
    up_close     the statement
  Lean 4 core plus hodge/AngleW, hodge/P1OctMap. Proofs by hand.
-/
import hodge.AngleW
import hodge.P1OctMap

namespace InjUp1
open Open.HodgeF LibRat Open.RQ P1OctBox P1OctMap AngleW

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg
local notation "T2" => A ratR.one ratR.one

/-- **An angle bound between constant pairs holds at one index with 2δ.** -/
theorem ang_cst (a0 a1 b0 b1 : GQ) (δ : Q) (hδ : PosQ δ) (h : AngleLe [cst a0, cst a1] [cst b0, cst b1] δ) :
    AngleLeN [a0, a1] [b0, b1] (addQ δ δ) := by
  obtain ⟨N0, hN⟩ := h δ hδ
  exact hN N0 (Nat.le_refl N0)

theorem one_mul_g (b : GQ) : gmul (oneQ, zeroQ) b = b := by
  apply pext
  · show A (M ratR.one b.1) (N (M ratR.zero b.2)) = b.1
    lib_ring
  · show A (M ratR.one b.2) (M ratR.zero b.1) = b.2
    lib_ring

theorem mul_one_g (b : GQ) : gmul b (oneQ, zeroQ) = b := by
  apply pext
  · show A (M b.1 ratR.one) (N (M b.2 ratR.zero)) = b.1
    lib_ring
  · show A (M b.1 ratR.zero) (M b.2 ratR.one) = b.2
    lib_ring

theorem g2_one : gnorm2 (oneQ, zeroQ) = ratR.one := by
  show A (M ratR.one ratR.one) (M ratR.zero ratR.zero) = ratR.one
  lib_ring

theorem close_id (f Q1 Q2 W : Q) :
    A (M (M f f) (M (A (A ratR.zero ratR.one) Q1) (A (A ratR.zero ratR.one) Q2)))
        (N (A (A (A (A ratR.zero ratR.zero) W) W) ratR.zero))
      = A (M (M f f) (M (A ratR.one Q1) (A ratR.one Q2))) (N (M T2 W)) := by
  lib_ring

/-- **Close lines [1 : q], [1 : q'] give close chart values.** -/
theorem up_close (q q' : GQ) (f : Q) (h : AngleLeN [(oneQ, zeroQ), q] [(oneQ, zeroQ), q'] f) :
    ratPos.nn (A (M (M f f) (M (A ratR.one (gnorm2 q)) (A ratR.one (gnorm2 q')))) (N (M T2 (gnorm2 (gsub q' q))))) := by
  have h' : ratPos.nn (A (M (M f f) (M (A (A ratR.zero (gnorm2 (oneQ, zeroQ))) (gnorm2 q))
      (A (A ratR.zero (gnorm2 (oneQ, zeroQ))) (gnorm2 q'))))
      (N (A (A (A (A ratR.zero (gnorm2 (gsub (gmul (oneQ, zeroQ) (oneQ, zeroQ)) (gmul (oneQ, zeroQ) (oneQ, zeroQ)))))
        (gnorm2 (gsub (gmul (oneQ, zeroQ) q') (gmul q (oneQ, zeroQ)))))
        (gnorm2 (gsub (gmul q (oneQ, zeroQ)) (gmul (oneQ, zeroQ) q')))) (gnorm2 (gsub (gmul q q') (gmul q q')))))) :=
    QLe.nn_sub_of_le h
  rw [zsq (gmul (oneQ, zeroQ) (oneQ, zeroQ)), zsq (gmul q q'), sw (oneQ, zeroQ) q (oneQ, zeroQ) q',
    one_mul_g, mul_one_g, g2_one, close_id] at h'
  exact h'

end InjUp1

#print axioms InjUp1.ang_cst
#print axioms InjUp1.one_mul_g
#print axioms InjUp1.mul_one_g
#print axioms InjUp1.g2_one
#print axioms InjUp1.close_id
#print axioms InjUp1.up_close
