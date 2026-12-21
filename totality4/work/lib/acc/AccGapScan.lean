/-
  lib/acc/AccGapScan.lean — T46 shared library, P vs NP cell 4 (A3-EW), amplification: the second branch of
  cell4_split as a nondeterministic gap test. For an instance x where the finite search easyB finds no easy witness,
  the procedure nsat "guess y0 among the words of length 2^w, accept when V x y0 holds and the amplified scan of D
  with the table of encAG y0 accepts" separates the two gap cases of a test formula D: if D has no satisfying input
  nsat rejects (gap_rej), and if at least half of the inputs satisfy D (and the size condition holds) nsat accepts as
  soon as x has some witness (gap_acc). This is the gap-SAT step of the Williams frame.
    anyC_allLen, nsat, gap_rej, gap_acc
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccCell4Split

namespace LibAccGapScan
open Found.Pnp815 LibAccEwAF2 LibAccAFSubst LibAccModelTr LibAccTailCount LibAccHardExists LibAccHardF
open LibAccSmallBias LibAccEwSplit LibAccEwHit LibAccEwProb LibAccEwAvg LibAccPrgNextBit LibAccNWDesThm
open LibAccConcatPrefix LibAccConcatHit LibAccScan LibAccLvRecon LibEulerCrit LibZp LibFFInst
open LibAccScanTab LibAccAmpScan LibAccAmpG LibAccAmpGF LibAccTailParam LibAccAmpGFP3 LibAccAdvEasy LibAccFieldTable
open LibKumTower LibAccAmpWitK LibAccEncLenA LibAccLEncT LibAccEasyL LibAccNoEasy LibAccEasyDec LibAccEncGBit
open LibAccClampV LibAccCell4Split

theorem anyC_allLen (c : List Bool → Bool) (n : Nat) (hc : ∀ w : List Bool, w.length = n → c w = false) :
    ∀ ws : List (List Bool), allLen n ws → anyC c ws = false
  | [], _ => rfl
  | w :: ws, h => by
    show (c w || anyC c ws) = false
    rw [hc w h.1, anyC_allLen c n hc ws h.2]
    rfl

/-- The nondeterministic gap test: guess a witness y0 of length 2^w and scan D with the table of its code. -/
def nsat (V : List Bool → List Bool → Bool) (x : List Bool) (m t kk M t2 w : Nat) (D : AF) : Bool :=
  anyC (fun y0 => V x y0 && scanB (nwD (lookT (cube ((k m + 1) * 2 ^ (t + 1))) (encAG (gfF (t2 + 1)) t2 y0))
    (tkL M (desC m t kk))) D (2 * ((k m + 1) * 2 ^ (t + 1)))) (cube (2 ^ w))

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

include hp hT hM hD ht2 hme hn hd hFb hB hall hE

theorem scan_noeasy (y0 : List Bool) (hy : y0.length = 2 ^ w) (hV : V x y0 = true) :
    (cntT (fun L => evA (asgB L) D) (cube M) = 0 →
      scanB (nwD (lookT (cube ((k m + 1) * 2 ^ (t + 1))) (encAG (gfF (t2 + 1)) t2 y0)) (tkL M (desC m t kk))) D
        (2 * ((k m + 1) * 2 ^ (t + 1))) = false) ∧
    (2 ^ M ≤ 2 * cntT (fun L => evA (asgB L) D) (cube M) →
      2 * (M * d) < 2 ^ (2 * ((k m + 1) * 2 ^ (t + 1))) * 2 ^ M →
      scanB (nwD (lookT (cube ((k m + 1) * 2 ^ (t + 1))) (encAG (gfF (t2 + 1)) t2 y0)) (tkL M (desC m t kk))) D
        (2 * ((k m + 1) * 2 ^ (t + 1))) = true) :=
  scan_wit_ampK V x y0 m t kk M d Mm D hp hT hM hD (2 ^ w) t2 μ e ht2 hme hn hy hV
    (no_easy_adv (gfF (t2 + 1)) V t2 w ((k m + 1) * 2 ^ (t + 1)) (Wsc m t kk D) Mm (2 ^ (t2 + 1) * 2 ^ t2 + 2 ^ e) x
      (hq_gf m t t2 ht2) Mh S L dd Fb B hFb hB hall (easyB_false V x w Mh dd Fb B hE)) hd

/-- **No satisfying input: the gap test rejects.** -/
theorem gap_rej (hc : cntT (fun L => evA (asgB L) D) (cube M) = 0) : nsat V x m t kk M t2 w D = false := by
  unfold nsat
  refine anyC_allLen _ (2 ^ w) (fun y0 hy => ?_) _ (allLen_cube (2 ^ w))
  cases hV : V x y0 with
  | false => rfl
  | true =>
    show (true && _) = false
    rw [(scan_noeasy V x m t kk M d Mm D hp hT hM hD w t2 μ e ht2 hme hn hd Mh S L dd Fb B hFb hB hall hE y0 hy hV).1 hc]
    rfl

/-- **At least half satisfying: the gap test accepts when x has a witness.** -/
theorem gap_acc (y0 : List Bool) (hy : y0.length = 2 ^ w) (hV : V x y0 = true)
    (hh : 2 ^ M ≤ 2 * cntT (fun L => evA (asgB L) D) (cube M))
    (hs : 2 * (M * d) < 2 ^ (2 * ((k m + 1) * 2 ^ (t + 1))) * 2 ^ M) : nsat V x m t kk M t2 w D = true := by
  have h1 := anyC_cube y0 (fun y0 => V x y0 && scanB (nwD (lookT (cube ((k m + 1) * 2 ^ (t + 1)))
    (encAG (gfF (t2 + 1)) t2 y0)) (tkL M (desC m t kk))) D (2 * ((k m + 1) * 2 ^ (t + 1)))) (by
      show (V x y0 && _) = true
      rw [hV, (scan_noeasy V x m t kk M d Mm D hp hT hM hD w t2 μ e ht2 hme hn hd Mh S L dd Fb B hFb hB hall hE y0 hy
        hV).2 hh hs]
      rfl)
  rw [hy] at h1
  exact h1

end

end LibAccGapScan

#print axioms LibAccGapScan.anyC_allLen
#print axioms LibAccGapScan.scan_noeasy
#print axioms LibAccGapScan.gap_rej
#print axioms LibAccGapScan.gap_acc
