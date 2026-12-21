/-
  lib/acc/AccEasyL.lean — T46 shared library, P vs NP cell 4 (A3-EW), amplification: easy_bound with the hall
  hypothesis stated for L′ itself. LBody F t q m G K A bs jb is the body of L′ on prefix data (truth table
  tabA q G, block count 2^(t+1), field tables of F) and position word jb. If every (G, A, bs) has a formula C of size
  ≤ S, ≤ L leaves, depth ≤ d and moduli ≤ Mh with evA (asgB (preT … ++ jb)) C = LBody … jb for all cube words jb of
  m bits, then the conclusion of easy_bound holds (easy_boundL).
    LBody, easy_boundL
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccLEncTFull

namespace LibAccEasyL
open Found.Pnp815 LibAccEwAF2 LibAccEwSplit LibAccEwAvg LibAccHardExists LibAccEwDegOps
open LibAccAdvice LibAccLChk LibAccEncGBit LibAccRestrict LibAccLBit LibAccLBitAdv LibAccAdvEasy LibAccAmpG
open LibAccTabRestrict LibAccFieldTable LibKumTower LibAccModelTr LibAccHardF LibAccTailCount LibAccToLC
open LibAccAFCode LibAccEncLenA LibAccClampV LibAccAdvClamp LibAccLayerC LibAccEasyForm LibAccEasyBound
open LibAccLBridge LibAccLEncT

section
variable {R : Type} (F : FFData R)

/-- The body of L′ on the prefix data of (G, K, A, bs) and position word jb. -/
def LBody (t q m : Nat) (G : AF) (K : Nat) (A : List Nat) (bs jb : List Bool) : Bool :=
  anySP (fun z => chkLBt t F.els.length (2 ^ (t + 1)) (tabL (addI F) F.els.length) (tabL (mulI F) F.els.length)
    (enc F F.K.zero) (enc F F.K.one) (tabA q G) K A bs z && bitAt z (valM jb)) (allBitsP (2 ^ m))

/-- **easy_bound with the hall hypothesis for L′.** -/
theorem easy_boundL (V : List Bool → List Bool → Bool) (t m q W Mm K : Nat) (x : List Bool)
    (hq : 2 ^ q = 2 * (F.els.length * 2 ^ t)) (Mh S L d Fb B : Nat)
    (hFb : 2 * (S + L + L + L) ≤ Fb) (hB : (m + Mh + 5) * (2 * (S + L + L + L)) ≤ B)
    (hall : ∀ (G : AF) (A : List Nat) (bs : List Bool), ∃ C : AF,
      ModLe Mh C ∧ szA C ≤ S ∧ LibAccRestrict.lvA C ≤ L ∧ dpA C ≤ d ∧
      ∀ j, j < 2 ^ m → evA (asgB (preT t F.els.length (2 ^ (t + 1)) (tabL (addI F) F.els.length)
        (tabL (mulI F) F.els.length) (enc F F.K.zero) (enc F F.K.one) (tabA q G) K A bs ++ getW (cube m) j)) C =
          LBody F t q m G K A bs (getW (cube m) j))
    (h : EasyAdvK V F t (2 ^ m) q W Mm K x) :
    ∃ y0 : List Bool, y0.length = 2 ^ m ∧ V x y0 = true ∧
      ∃ f : AF, ModLe Mh f ∧ dpA f ≤ d + 2 ∧ mzP f < Fb ∧ (encAP f []).length < B ∧ tabA m f = y0 :=
  easy_bound V F t m q W Mm K x hq
    (fun G K A bs => preT t F.els.length (2 ^ (t + 1)) (tabL (addI F) F.els.length) (tabL (mulI F) F.els.length)
      (enc F F.K.zero) (enc F F.K.one) (tabA q G) K A bs) Mh S L d Fb B hFb hB
    (fun G A bs => match hall G A bs with
      | ⟨C, h1, h2, h3, h4, h5⟩ => ⟨C, h1, h2, h3, h4, fun j hj => (h5 j hj).trans (lprimeT_eq F t q m G K A bs j hj)⟩)
    h

end

end LibAccEasyL

#print axioms LibAccEasyL.easy_boundL
