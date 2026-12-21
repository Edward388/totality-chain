/-
  lib/acc/AccEasyBound.lean — T46 shared library, P vs NP cell 4 (A3-EW), amplification: the two numeric conditions of
  the easy-witness frame (Found.Pnp824.EasyAcc) from easy_form. If 2 (S + 3L) ≤ Fb then mzP f < Fb, and if
  (m + Mh + 5) · 2 (S + 3L) ≤ B then |encAP f []| < B (easy_bound).
    easy_bound
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccEasyForm

namespace LibAccEasyBound
open Found.Pnp815 LibAccEwAF2 LibAccEwSplit LibAccEwAvg LibAccHardExists LibAccEwDegOps
open LibAccAdvice LibAccLChk LibAccEncGBit LibAccRestrict LibAccLBit LibAccLBitAdv LibAccAdvEasy LibAccAmpG
open LibAccTabRestrict LibAccFieldTable LibKumTower LibAccModelTr LibAccHardF LibAccTailCount LibAccToLC
open LibAccAFCode LibAccEncLenA LibAccClampV LibAccAdvClamp LibAccLayerC LibAccEasyForm

/-- **The numeric conditions of EasyAcc.** -/
theorem easy_bound {R : Type} (V : List Bool → List Bool → Bool) (F : FFData R) (t m q W Mm K : Nat) (x : List Bool)
    (hq : 2 ^ q = 2 * (F.els.length * 2 ^ t))
    (enc : AF → Nat → List Nat → List Bool → List Bool) (Mh S L d Fb B : Nat)
    (hFb : 2 * (S + L + L + L) ≤ Fb) (hB : (m + Mh + 5) * (2 * (S + L + L + L)) ≤ B)
    (hall : ∀ (G : AF) (A : List Nat) (bs : List Bool), ∃ C : AF,
      ModLe Mh C ∧ szA C ≤ S ∧ LibAccRestrict.lvA C ≤ L ∧ dpA C ≤ d ∧
      ∀ j, j < 2 ^ m → evA (asgB (enc G K A bs ++ getW (cube m) j)) C = bitLB F t q G K A bs (2 ^ m) j)
    (h : EasyAdvK V F t (2 ^ m) q W Mm K x) :
    ∃ y0 : List Bool, y0.length = 2 ^ m ∧ V x y0 = true ∧
      ∃ f : AF, ModLe Mh f ∧ dpA f ≤ d + 2 ∧ mzP f < Fb ∧ (encAP f []).length < B ∧ tabA m f = y0 :=
  match easy_form V F t m q W Mm K x hq enc Mh S L d hall h with
  | ⟨y0, hy, hV, _, _, _, _, _, _, f, hM, _, _, _, hd, hmz, hen, htab⟩ =>
    ⟨y0, hy, hV, f, hM, hd, Nat.le_trans hmz hFb,
      Nat.le_trans hen (Nat.le_trans (Nat.mul_le_mul (Nat.le_refl _) hmz) hB), htab⟩

end LibAccEasyBound

#print axioms LibAccEasyBound.easy_bound
