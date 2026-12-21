/-
  lib/acc/AccAdvEasy.lean — T46 shared library, P vs NP cell 4 (A3-EW), amplification: the advice-easy case. If
  EasyAdvG V F t n q W Mm K x holds (2^q = 2|F|·2^t), then x has a witness y0 (|y0| = n, V x y0 = true) with a formula
  G of weight ≤ W and advice positions A, (|A| + 1)·n ≤ |F|, such that the advice-bit language at (G, K, A, advB A y0)
  gives every bit of y0 and its table over i < n is y0 (adv_easy) — provided K ≤ the agreement of G with the code of
  y0, which is part of AdvDetG's use in amp_link_g (here an explicit hypothesis form EasyAdvK).
    EasyAdvK, adv_easy
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccLBitTab

namespace LibAccAdvEasy
open Found.Pnp815 LibAccEwAF2 LibAccAFSubst LibAccModelTr LibAccTailCount LibAccHardExists LibAccHardF
open LibAccSmallBias LibAccEwSplit LibAccEwHit LibAccEwProb LibAccEwAvg LibAccPrgNextBit LibAccNWDesThm
open LibAccConcatPrefix LibAccConcatHit LibAccScan LibAccLvRecon LibEulerCrit LibZp LibFFInst
open LibAccJohnson1 LibAccAdvice LibAccAmpLink LibAccAmpG LibAccLBitAdv LibAccLBitTab LibAccFieldTable LibKumTower

/-- Some witness of x has a small formula agreeing with its code in at least K places and advice determining it. -/
def EasyAdvK {R : Type} (V : List Bool → List Bool → Bool) (F : FFData R) (t n q W Mm K : Nat) (x : List Bool) : Prop :=
  ∃ y0 : List Bool, y0.length = n ∧ V x y0 = true ∧ ∃ G : AF, ModLe Mm G ∧ 3 * szA G + lvA G ≤ W ∧
    K ≤ cntT (fun w => beq' (evA (asgB w) G) (lookT (cube q) (encAG F t y0) w)) (cube q) ∧
    AdvDetG F t n q K G y0

/-- **The advice-easy case gives an exactly described witness.** -/
theorem adv_easy {R : Type} (V : List Bool → List Bool → Bool) (F : FFData R) (t n q W Mm K : Nat) (x : List Bool)
    (hq : 2 ^ q = 2 * (F.els.length * 2 ^ t)) (h : EasyAdvK V F t n q W Mm K x) :
    ∃ y0 : List Bool, y0.length = n ∧ V x y0 = true ∧ ∃ G : AF, ModLe Mm G ∧ 3 * szA G + lvA G ≤ W ∧
      ∃ A : List Nat, (A.length + 1) * n ≤ F.els.length ∧
        (∀ i, bitLB F t q G K A (advB A y0) n i = bitAt y0 i) ∧
        genO (fun i => bitLB F t q G K A (advB A y0) n i) 0 n = y0 :=
  match h with
  | ⟨y0, hy, hV, G, hM, hW, hK, A, hA, hu⟩ =>
    ⟨y0, hy, hV, G, hM, hW, A, hA, fun i => bitLB_eq F t q n hq G K A y0 hy hK hu i,
      tab_bitLB F t q n hq G K A y0 hy hK hu⟩

end LibAccAdvEasy

#print axioms LibAccAdvEasy.adv_easy
