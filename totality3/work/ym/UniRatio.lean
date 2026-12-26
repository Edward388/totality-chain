/-
  ym/UniRatio — T45, CL1-b3, step 4b: the open statement behind the box coupling, isolated as one exchange of quantifiers.
    BoxLow i C   on the box of side 2^(i+1): 1 ≤ C e_N(Cβ) ratS(β) + δ for every β ≥ 0, δ > 0 and all large even orders N,
                 that is ratS(β) ≥ e^(−Cβ)/C
    box_low      **for every box there is such a C** (proved; the C of the proof is 2·4^(i+1))
    UniLowCell   one C for all boxes.  OPEN: this is a statement, not a theorem.
  The method of ym/TwoLow and ym/RatUni gives the coefficient of β uniformly but loses a constant for every link, so it does not prove
  UniLowCell.  UniLowCell removes the volume from the comparison; the gain κ t² of ym/CloseQ is a further, sharper statement.
  Lean 4 core only, no axioms.
-/
import ym.RatUni

namespace UniRatio

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing HaarGenP HaarGenI
open TwistBox RpLim TwoUp RatUp RatLow
open SU2Char (cN)

/-- the ratio of the box of side 2^(i+1) is at least e^(−Cβ)/C, in truncated form -/
def BoxLow (i C : Nat) : Prop := ∀ β : Q, ratO.le ratR.zero β → ∀ δ : Q, ratPos.nn δ → δ ≠ ratR.zero → ∃ N0, ∀ m, N0 ≤ 2 * m + 2 →
  ratO.le ratR.one (ratR.add (ratR.mul (ratR.mul (cN ratR C) (ee (2 * m + 2) (ratR.mul β (cN ratR C)))) (TwistRat.ratS (i + 1) β (2 * m + 2))) δ)

/-- **the open cell**: one constant for all boxes -/
def UniLowCell : Prop := ∃ C : Nat, ∀ i : Nat, BoxLow i C

/-- **every single box has a constant** -/
theorem box_low (i : Nat) : ∃ C : Nat, BoxLow i C := by
  obtain ⟨n, en⟩ := RatLow.pw_suc (i + 1)
  refine ⟨2 ^ (i + 1) * 2 ^ (i + 1) * 2, fun β hβ δ hδ hδ0 => ?_⟩
  have d2 : ratR.add (ratR.mul δ RpTwist.hf) (ratR.mul δ RpTwist.hf) = δ := by
    refine Eq.trans (b := ratR.mul δ (ratR.add RpTwist.hf RpTwist.hf)) (by lib_ring) ?_
    rw [RpTwist.hf2]
    lib_ring
  obtain ⟨N0, h⟩ := err_small (bL (i + 1) β) (ratR.mul δ RpTwist.hf) (BoxConv.nn0 (bL_nn (i + 1) β hβ)) (ratPos.nn_mul _ _ hδ (BoxConv.nn0 RpTwist.hf_nn)) (fun e => hδ0 (by
    rw [← d2, e]
    lib_ring))
  obtain ⟨N1, h1⟩ := TwistRat.ratS_bd i β hβ δ hδ hδ0
  refine ⟨N0 + N1, fun m hm => ?_⟩
  obtain ⟨j, ej⟩ := LibNatSub.le_ex (Nat.le_trans (Nat.le_add_right N0 N1) hm)
  have r0 := (h1 m (Nat.le_trans (Nat.le_add_left N1 N0) hm)).1.1
  have t : ratO.le (TT (bL (i + 1) β) (2 * m + 2)) (ratR.mul δ RpTwist.hf) := by
    apply VThetaLo.le_of_sub_nn ratR ratO
    rw [ej]
    exact BoxConv.le0 (h j)
  have a := UVRec.to_sub ratR ratO _ _ (ratS_low i β hβ m)
  have q : ratR.mul (ratR.mul (cN ratR (2 ^ (i + 1))) (cN ratR (2 ^ (i + 1)))) two = cN ratR (2 ^ (i + 1) * 2 ^ (i + 1) * 2) := by
    rw [SU2CharExp.cN_mul, SU2CharExp.cN_mul]
    first
      | rfl
      | (refine congrArg (ratR.mul _) ?_
         show ratR.add ratR.one ratR.one = ratR.add ratR.one (ratR.add ratR.one ratR.zero)
         lib_ring)
  rw [q] at a
  have c1 : ratO.le ratR.one (cN ratR (2 ^ (i + 1) * 2 ^ (i + 1) * 2)) := by
    have e : 2 ^ (i + 1) * 2 ^ (i + 1) * 2 = (2 * n * n + 4 * n + 1) + 1 := by
      rw [en]
      lib_nat
    rw [e]
    refine UVRec.of_cert ratR ratO _ _ _ (B2Box.cN_nn ratR ratO one_nn (2 * n * n + 4 * n + 1)) ?_
    show ratR.add (ratR.add ratR.one (cN ratR (2 * n * n + 4 * n + 1))) (ratR.neg ratR.one) = _
    lib_ring
  have p := ratO.mul_nonneg _ _ (UVRec.to_sub ratR ratO _ _ c1) (ratO.mul_nonneg _ _ (ev_nn (ratR.mul β (cN ratR (2 ^ (i + 1) * 2 ^ (i + 1) * 2))) m) r0)
  have t2 := UVRec.to_sub ratR ratO _ _ t
  generalize ee (2 * m + 2) (ratR.mul β (cN ratR (2 ^ (i + 1) * 2 ^ (i + 1) * 2))) = E at *
  generalize cN ratR (2 ^ (i + 1) * 2 ^ (i + 1) * 2) = C at *
  generalize TwistRat.ratS (i + 1) β (2 * m + 2) = r at *
  generalize TT (bL (i + 1) β) (2 * m + 2) = T at *
  rw [← d2]
  generalize ratR.mul δ RpTwist.hf = d at *
  exact UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ (UVRec.nn_add ratR ratO _ _ a p) (UVRec.nn_add ratR ratO _ _ t2 t2)) (by lib_ring)

end UniRatio

#print axioms UniRatio.box_low
#print axioms UniRatio.UniLowCell
