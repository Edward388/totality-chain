/-
  lib/acc/AccEasyTabS.lean — T46 shared library, P vs NP cell 4 (A3-EW), amplification: easy_tab with sizes. If the
  hall formulas C for the bit language have moduli ≤ Mh, size ≤ S, leaves ≤ L and depth ≤ d, then an advice-easy
  witness y0 (n = 2^m) is the truth table of a formula g with ModLe Mh g, szA g ≤ S + L, dpA g ≤ d + 1
  (easy_tab_sz) — the shape of Pnp824's EasyAcc (an ACC0 formula whose table is the witness).
    easy_tab_sz
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccEasyTab

namespace LibAccEasyTabS
open Found.Pnp815 LibAccEwAF2 LibAccEwSplit LibAccEwAvg LibAccHardExists LibAccEwDegOps
open LibAccAdvice LibAccLChk LibAccEncGBit LibAccRestrict LibAccLBitAdv LibAccAdvEasy LibAccAmpG LibAccTabRestrict
open LibAccFieldTable LibKumTower LibAccModelTr LibAccHardF LibAccTailCount LibAccToLC

/-- **Advice-easy witnesses are truth tables of small ACC formulas.** -/
theorem easy_tab_sz {R : Type} (V : List Bool → List Bool → Bool) (F : FFData R) (t m q W Mm K : Nat) (x : List Bool)
    (hq : 2 ^ q = 2 * (F.els.length * 2 ^ t))
    (enc : AF → Nat → List Nat → List Bool → List Bool) (Mh S L d : Nat)
    (hall : ∀ (G : AF) (A : List Nat) (bs : List Bool), ∃ C : AF,
      ModLe Mh C ∧ szA C ≤ S ∧ LibAccRestrict.lvA C ≤ L ∧ dpA C ≤ d ∧
      ∀ j, j < 2 ^ m → evA (asgB (enc G K A bs ++ getW (cube m) j)) C = bitLB F t q G K A bs (2 ^ m) j)
    (h : EasyAdvK V F t (2 ^ m) q W Mm K x) :
    ∃ y0 : List Bool, y0.length = 2 ^ m ∧ V x y0 = true ∧
      ∃ g : AF, ModLe Mh g ∧ szA g ≤ S + L ∧ dpA g ≤ d + 1 ∧ tabA m g = y0 :=
  match h with
  | ⟨y0, hy, hV, G, _, _, hK, A, _, hu⟩ =>
    match hall G A (advB A y0) with
    | ⟨C, hM, hS, hL, hd, hC⟩ =>
      ⟨y0, hy, hV, rs (enc G K A (advB A y0)).length (enc G K A (advB A y0)) C,
        mods_rs _ _ Mh C hM,
        Nat.le_trans (sz_rs _ _ C) (Nat.add_le_add hS hL),
        Nat.le_trans (dp_rs _ _ C) (Nat.succ_le_succ hd),
        tab_rs C _ m y0 hy (fun j hj => (hC j hj).trans (bitLB_eq F t q (2 ^ m) hq G K A y0 hy hK hu j))⟩

end LibAccEasyTabS

#print axioms LibAccEasyTabS.easy_tab_sz
