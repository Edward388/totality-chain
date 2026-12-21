/-
  lib/acc/AccNoEasy.lean — T46 shared library, P vs NP cell 4 (A3-EW), amplification: the hypothesis hNo of
  scan_wit_ampK in contrapositive form. If x has no witness y0 of length 2^m that is the table of a formula with
  moduli ≤ Mh, depth ≤ d + 2, nesting below Fb and code shorter than B (NoEasyW), then under the hall hypothesis for
  L′ and the numeric conditions, EasyAdvK fails at x (no_easy_adv).
    NoEasyW, no_easy_adv
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccValM

namespace LibAccNoEasy
open Found.Pnp815 LibAccEwAF2 LibAccEwSplit LibAccEwAvg LibAccHardExists LibAccEwDegOps
open LibAccAdvice LibAccLChk LibAccEncGBit LibAccRestrict LibAccLBit LibAccLBitAdv LibAccAdvEasy LibAccAmpG
open LibAccTabRestrict LibAccFieldTable LibKumTower LibAccModelTr LibAccHardF LibAccTailCount LibAccToLC
open LibAccAFCode LibAccEncLenA LibAccClampV LibAccAdvClamp LibAccLayerC LibAccEasyForm LibAccEasyBound
open LibAccLBridge LibAccLEncT LibAccEasyL

/-- x has no witness of length 2^m tabulated by a small formula. -/
def NoEasyW (V : List Bool → List Bool → Bool) (m Mh d Fb B : Nat) (x : List Bool) : Prop :=
  ∀ f : AF, ModLe Mh f → dpA f ≤ d + 2 → mzP f < Fb → (encAP f []).length < B → V x (tabA m f) = true → False

section
variable {R : Type} (F : FFData R)

/-- **hNo from the absence of easy witnesses.** -/
theorem no_easy_adv (V : List Bool → List Bool → Bool) (t m q W Mm K : Nat) (x : List Bool)
    (hq : 2 ^ q = 2 * (F.els.length * 2 ^ t)) (Mh S L d Fb B : Nat)
    (hFb : 2 * (S + L + L + L) ≤ Fb) (hB : (m + Mh + 5) * (2 * (S + L + L + L)) ≤ B)
    (hall : ∀ (G : AF) (A : List Nat) (bs : List Bool), ∃ C : AF,
      ModLe Mh C ∧ szA C ≤ S ∧ LibAccRestrict.lvA C ≤ L ∧ dpA C ≤ d ∧
      ∀ j, j < 2 ^ m → evA (asgB (preT t F.els.length (2 ^ (t + 1)) (tabL (addI F) F.els.length)
        (tabL (mulI F) F.els.length) (enc F F.K.zero) (enc F F.K.one) (tabA q G) K A bs ++ getW (cube m) j)) C =
          LBody F t q m G K A bs (getW (cube m) j))
    (hno : NoEasyW V m Mh d Fb B x) :
    ¬ EasyAdvK V F t (2 ^ m) q W Mm K x := fun h =>
  match easy_boundL F V t m q W Mm K x hq Mh S L d Fb B hFb hB hall h with
  | ⟨y0, _, hV, f, hM, hd, hmz, hen, htab⟩ => hno f hM hd hmz hen (by rw [htab]; exact hV)

end

end LibAccNoEasy

#print axioms LibAccNoEasy.no_easy_adv
