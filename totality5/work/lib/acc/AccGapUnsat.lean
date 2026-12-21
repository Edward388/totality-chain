/-
  lib/acc/AccGapUnsat.lean — T46 shared library, P vs NP cell 4 (A3-EW), amplification: the gap UNSAT test in
  the shape of window 5's gapSolv (found/Pnp2153: no satisfying input → some run accepts; at least half satisfying
  → every run rejects), with the instance x fixed. nunsat guesses a witness y0 of x and accepts when V x y0 holds and
  the amplified scan of D rejects. If x has a witness and D has no satisfying input, nunsat accepts (unsat_acc, no
  hardness used). If x has no easy witness (easyB false) under the small-formula hypothesis, then for every test
  formula satisfied by at least half of the inputs every guessed y0 is rejected (unsat_rej_all).
    nunsat, unsat_acc, unsat_rej_one, unsat_rej_all
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccGapParam

namespace LibAccGapUnsat
open Found.Pnp815 LibAccEwAF2 LibAccAFSubst LibAccModelTr LibAccTailCount LibAccHardExists LibAccHardF
open LibAccSmallBias LibAccEwSplit LibAccEwHit LibAccEwProb LibAccEwAvg LibAccPrgNextBit LibAccNWDesThm
open LibAccConcatPrefix LibAccConcatHit LibAccScan LibAccLvRecon LibEulerCrit LibZp LibFFInst
open LibAccScanTab LibAccAmpScan LibAccAmpG LibAccAmpGF LibAccTailParam LibAccAmpGFP3 LibAccAdvEasy LibAccFieldTable
open LibKumTower LibAccAmpWitK LibAccEncLenA LibAccLEncT LibAccEasyL LibAccNoEasy LibAccEasyDec LibAccEncGBit
open LibAccClampV LibAccCell4Split LibAccGapScan
open LibAccGapScanG

/-- Gap UNSAT test with the instance x fixed: guess y0, accept when V x y0 holds and the scan rejects. -/
def nunsat (V : List Bool → List Bool → Bool) (x : List Bool) (m t kk M t2 w : Nat) (D : AF) : Bool :=
  anyC (fun y0 => V x y0 && !scanB (nwD (lookT (cube ((k m + 1) * 2 ^ (t + 1))) (encAG (gfF (t2 + 1)) t2 y0))
    (tkL M (desC m t kk))) D (2 * ((k m + 1) * 2 ^ (t + 1)))) (cube (2 ^ w))

/-- **No satisfying input: accepted, as soon as x has a witness (no hardness).** -/
theorem unsat_acc (V : List Bool → List Bool → Bool) (x : List Bool) (m t kk M t2 w : Nat)
    (hM : M ≤ (k m + 1) ^ kk) (D : AF) (hc : cntT (fun L => evA (asgB L) D) (cube M) = 0)
    (y0 : List Bool) (hy : y0.length = 2 ^ w) (hV : V x y0 = true) : nunsat V x m t kk M t2 w D = true := by
  have h1 := anyC_cube y0 (fun y0 => V x y0 && !scanB (nwD (lookT (cube ((k m + 1) * 2 ^ (t + 1)))
    (encAG (gfF (t2 + 1)) t2 y0)) (tkL M (desC m t kk))) D (2 * ((k m + 1) * 2 ^ (t + 1)))) (by
      show (V x y0 && !_) = true
      rw [hV, scan_rej_all m t kk M hM D hc]
      rfl)
  rw [hy] at h1
  exact h1

section
variable (V : List Bool → List Bool → Bool) (x : List Bool)
    (m t kk M d Mm : Nat) (D : AF) (hp : Prime1 (k m)) (hT : k m + 1 ≤ 2 ^ (t + 1))
    (hM : M ≤ (k m + 1) ^ kk) (hD : ModLe Mm D)
    (w t2 μ e : Nat) (ht2 : t2 + 1 = (k m + 1) * 2 ^ t) (hme : μ + e = (t2 + 1) + t2)
    (hn : 2 * 2 ^ w * (2 ^ μ * 2 ^ μ) ≤ 2 ^ (t2 + 1))
    (hd : 2 ^ ((k m + 1) * 2 ^ (t + 1)) * 2 ^ M * 2 ^ e ≤ d)
    (Mh S L dd Fb B : Nat) (hFb : 2 * (S + L + L + L) ≤ Fb) (hB : (w + Mh + 5) * (2 * (S + L + L + L)) ≤ B)
    (hall : ∀ (G : AF) (A : List Nat) (bs : List Bool), ∃ C : AF,
      ModLe Mh C ∧ szA C ≤ S ∧ LibAccRestrict.lvA C ≤ L ∧ dpA C ≤ dd ∧
      ∀ j, j < 2 ^ w → evA (asgB (preT t2 (gfF (t2 + 1)).els.length (2 ^ (t2 + 1))
        (tabL (addI (gfF (t2 + 1))) (gfF (t2 + 1)).els.length) (tabL (mulI (gfF (t2 + 1))) (gfF (t2 + 1)).els.length)
        (enc (gfF (t2 + 1)) (gfF (t2 + 1)).K.zero) (enc (gfF (t2 + 1)) (gfF (t2 + 1)).K.one)
        (tabA ((k m + 1) * 2 ^ (t + 1)) G) (2 ^ (t2 + 1) * 2 ^ t2 + 2 ^ e) A bs ++ getW (cube w) j)) C =
          LBody (gfF (t2 + 1)) t2 ((k m + 1) * 2 ^ (t + 1)) w G (2 ^ (t2 + 1) * 2 ^ t2 + 2 ^ e) A bs (getW (cube w) j))
    (hE : easyB V x w Mh dd Fb B = false)
    (hh : 2 ^ M ≤ 2 * cntT (fun L => evA (asgB L) D) (cube M))
    (hs : 2 * (M * d) < 2 ^ (2 * ((k m + 1) * 2 ^ (t + 1))) * 2 ^ M)

include hp hT hM hD ht2 hme hn hd hFb hB hall hE hh hs

theorem unsat_rej_one (y0 : List Bool) (hy : y0.length = 2 ^ w) :
    (V x y0 && !scanB (nwD (lookT (cube ((k m + 1) * 2 ^ (t + 1))) (encAG (gfF (t2 + 1)) t2 y0))
      (tkL M (desC m t kk))) D (2 * ((k m + 1) * 2 ^ (t + 1)))) = false := by
  cases hV : V x y0 with
  | false => rfl
  | true =>
    show (true && !_) = false
    rw [(scan_noeasy V x m t kk M d Mm D hp hT hM hD w t2 μ e ht2 hme hn hd Mh S L dd Fb B hFb hB hall hE y0 hy
      hV).2 hh hs]
    rfl

/-- **At least half satisfying: every guessed witness is rejected.** -/
theorem unsat_rej_all : nunsat V x m t kk M t2 w D = false :=
  anyC_allLen _ (2 ^ w) (fun y0 hy => unsat_rej_one V x m t kk M d Mm D hp hT hM hD w t2 μ e ht2 hme hn hd
    Mh S L dd Fb B hFb hB hall hE hh hs y0 hy) _ (allLen_cube (2 ^ w))

end

end LibAccGapUnsat

#print axioms LibAccGapUnsat.unsat_acc
#print axioms LibAccGapUnsat.unsat_rej_one
#print axioms LibAccGapUnsat.unsat_rej_all
