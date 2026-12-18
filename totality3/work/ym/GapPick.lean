/-
  ym/GapPick — T45C-g5 step 8: choosing a small positive rational.  For L ≥ 0 and P > 0 the rational
      E = P / (L + P + 1)
  satisfies 0 < E ≤ 1 and L·E ≤ P; this meets the E-linear smallness condition of ym/GapSmall.
    pick   ∃ E > 0, E ≤ 1, L E ≤ P
  Lean 4 core only, no axioms.
-/
import ym.GapSmall
import ym.RNonnegOf

namespace GapPick

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing

theorem pick (L P : Q) (hL : ratO.le ratR.zero L) (hP : ratPos.nn P) (hP0 : P ≠ ratR.zero) :
    ∃ E, ratPos.nn E ∧ E ≠ ratR.zero ∧ ratO.le E ratR.one ∧ ratO.le (ratR.mul L E) P := by
  have hP' : ratO.le ratR.zero P := nn_of_eq (by unfold sub; lib_ring) hP
  have hLP : ratO.le ratR.zero (ratR.add L P) := TMZ.nn_add ratR ratO _ _ hL hP'
  have hLPn : ratPos.nn (ratR.add L P) := nn_of_eq (by unfold sub; lib_ring) hLP
  have hD0 := RNonnegOf.add_one_ne (ratR.add L P) hLPn
  have hDn : ratPos.nn (ratR.add (ratR.add L P) ratR.one) := ratPos.nn_add _ _ hLPn (LibOF.nn_one ratR ratPos)
  have hD : ratO.le ratR.zero (ratR.add (ratR.add L P) ratR.one) := nn_of_eq (by unfold sub; lib_ring) hDn
  have hi := LibOF.OF.mul_inv ratOF (ratR.add (ratR.add L P) ratR.one) hD0
  have hin := LibOF.nn_inv ratR ratPos ratOF _ hDn hD0
  have hin0 : ratOF.inv (ratR.add (ratR.add L P) ratR.one) ≠ ratR.zero := fun h0 => by
    rw [h0] at hi
    exact LibRat.one_ne_zero (hi.symm.trans (by lib_ring))
  refine ⟨ratR.mul P (ratOF.inv (ratR.add (ratR.add L P) ratR.one)), ratPos.nn_mul _ _ hP hin,
    LibCRealOrd.mul_ne_zero' ratR ratPos ratOF hP0 hin0, ?_, ?_⟩
  · have key : ratR.mul (ratR.mul P (ratOF.inv (ratR.add (ratR.add L P) ratR.one))) (ratR.add (ratR.add L P) ratR.one) = P := by
      have s : ratR.mul (ratR.mul P (ratOF.inv (ratR.add (ratR.add L P) ratR.one))) (ratR.add (ratR.add L P) ratR.one) =
          ratR.mul P (ratR.mul (ratR.add (ratR.add L P) ratR.one) (ratOF.inv (ratR.add (ratR.add L P) ratR.one))) := by
        generalize ratOF.inv (ratR.add (ratR.add L P) ratR.one) = j; lib_ring
      rw [s, hi]; lib_ring
    refine ratO.pos_cancel _ _ _ hD hD0 ?_
    rw [key]
    exact RatioGap.le_of_sub ratR ratO _ _ (TMZ.nn_eq ratR ratO _ _ (by lib_ring) (TMZ.nn_add ratR ratO _ _ hL one_nn))
  · have hE : ratO.le ratR.zero (ratR.mul P (ratOF.inv (ratR.add (ratR.add L P) ratR.one))) :=
      nn_of_eq (by unfold sub; lib_ring) (ratPos.nn_mul _ _ hP hin)
    have q : ratR.add P (ratR.neg (ratR.mul L (ratR.mul P (ratOF.inv (ratR.add (ratR.add L P) ratR.one))))) =
        ratR.mul (ratR.mul P (ratOF.inv (ratR.add (ratR.add L P) ratR.one))) (ratR.add P ratR.one) := by
      have s : P = ratR.mul P (ratR.mul (ratR.add (ratR.add L P) ratR.one) (ratOF.inv (ratR.add (ratR.add L P) ratR.one))) := by
        rw [hi]; lib_ring
      have t : ratR.add (ratR.mul P (ratR.mul (ratR.add (ratR.add L P) ratR.one) (ratOF.inv (ratR.add (ratR.add L P) ratR.one))))
          (ratR.neg (ratR.mul L (ratR.mul P (ratOF.inv (ratR.add (ratR.add L P) ratR.one))))) =
          ratR.mul (ratR.mul P (ratOF.inv (ratR.add (ratR.add L P) ratR.one))) (ratR.add P ratR.one) := by
        generalize ratOF.inv (ratR.add (ratR.add L P) ratR.one) = j
        lib_ring
      exact (congrArg (fun z => ratR.add z
        (ratR.neg (ratR.mul L (ratR.mul P (ratOF.inv (ratR.add (ratR.add L P) ratR.one)))))) s).trans t
    exact RatioGap.le_of_sub ratR ratO _ _ (TMZ.nn_eq ratR ratO _ _ q.symm
      (ratO.mul_nonneg _ _ hE (TMZ.nn_add ratR ratO _ _ hP' one_nn)))

end GapPick

#print axioms GapPick.pick
