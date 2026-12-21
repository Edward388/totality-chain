/-
  lib/acc/AccEasyTab.lean — T46 shared library, P vs NP cell 4 (A3-EW), amplification: the advice-easy case gives a
  formula whose truth table is the witness. With n = 2^m, if EasyAdvK holds and, for the witness, formula G and
  advice A it provides, some formula C on inputs pre ++ w (pre = enc (G, K, A, advB A y0) for any prefix encoding
  enc) agrees with the advice-bit language on every j < 2^m, then tabA m (rs |pre| pre C) = y0 for a witness y0 of x
  (easy_tab). The hypothesis on C is what the hall assumption supplies for the bit language.
    easy_tab
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccTabRestrict

namespace LibAccEasyTab
open Found.Pnp815 LibAccEwAF2 LibAccEwSplit LibAccEwAvg LibAccHardExists LibAccEwDegOps
open LibAccAdvice LibAccLChk LibAccEncGBit LibAccRestrict LibAccLBitAdv LibAccAdvEasy LibAccAmpG LibAccTabRestrict
open LibAccFieldTable LibKumTower LibAccModelTr LibAccHardF LibAccTailCount

/-- **Advice-easy witnesses are truth tables of restricted bit-language formulas.** -/
theorem easy_tab {R : Type} (V : List Bool → List Bool → Bool) (F : FFData R) (t m q W Mm K : Nat) (x : List Bool)
    (hq : 2 ^ q = 2 * (F.els.length * 2 ^ t))
    (enc : AF → Nat → List Nat → List Bool → List Bool)
    (hall : ∀ (G : AF) (A : List Nat) (bs : List Bool), ∃ C : AF,
      ∀ j, j < 2 ^ m → evA (asgB (enc G K A bs ++ getW (cube m) j)) C = bitLB F t q G K A bs (2 ^ m) j)
    (h : EasyAdvK V F t (2 ^ m) q W Mm K x) :
    ∃ y0 : List Bool, y0.length = 2 ^ m ∧ V x y0 = true ∧ ∃ G : AF, ModLe Mm G ∧ 3 * szA G + LibAccAFSubst.lvA G ≤ W ∧
      ∃ A : List Nat, ∃ C : AF,
        tabA m (rs (enc G K A (advB A y0)).length (enc G K A (advB A y0)) C) = y0 :=
  match h with
  | ⟨y0, hy, hV, G, hM, hW, hK, A, _, hu⟩ =>
    match hall G A (advB A y0) with
    | ⟨C, hC⟩ =>
      ⟨y0, hy, hV, G, hM, hW, A, C,
        tab_rs C _ m y0 hy (fun j hj => (hC j hj).trans (bitLB_eq F t q (2 ^ m) hq G K A y0 hy hK hu j))⟩

end LibAccEasyTab

#print axioms LibAccEasyTab.easy_tab
