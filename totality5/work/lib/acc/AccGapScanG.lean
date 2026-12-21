/-
  lib/acc/AccGapScanG.lean — T46 shared library, P vs NP cell 4 (A3-EW), amplification: the gap test with the
  instance guessed too. nsatG guesses x among the words of length l and runs nsat. Rejection needs no hardness: the
  scan of an unsatisfiable test formula rejects for every guessed witness and every guessed instance (scan_rej_all,
  gap_rejG; only M ≤ (k m + 1)^kk). Acceptance: if some instance x of length l has no easy witness (easyB false),
  satisfies the small-formula hypothesis and has a witness, then nsatG accepts every test formula satisfied by at
  least half of the inputs (gap_accG).
    anyC_false, nsatG, len_gen, scan_rej_all, nsat_rej_all, gap_rejG, gap_accG
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccGapScan

namespace LibAccGapScanG
open Found.Pnp815 LibAccEwAF2 LibAccAFSubst LibAccModelTr LibAccTailCount LibAccHardExists LibAccHardF
open LibAccSmallBias LibAccEwSplit LibAccEwHit LibAccEwProb LibAccEwAvg LibAccPrgNextBit LibAccNWDesThm
open LibAccConcatPrefix LibAccConcatHit LibAccScan LibAccLvRecon LibEulerCrit LibZp LibFFInst
open LibAccScanTab LibAccAmpScan LibAccAmpG LibAccAmpGF LibAccTailParam LibAccAmpGFP3 LibAccAdvEasy LibAccFieldTable
open LibKumTower LibAccAmpWitK LibAccEncLenA LibAccLEncT LibAccEasyL LibAccNoEasy LibAccEasyDec LibAccEncGBit
open LibAccClampV LibAccCell4Split LibAccGapScan

theorem anyC_false (c : List Bool → Bool) (hc : ∀ w, c w = false) : ∀ ws : List (List Bool), anyC c ws = false
  | [] => rfl
  | w :: ws => by
    show (c w || anyC c ws) = false
    rw [hc w, anyC_false c hc ws]
    rfl

/-- Guess the instance x of length l as well. -/
def nsatG (V : List Bool → List Bool → Bool) (m t kk M t2 w l : Nat) (D : AF) : Bool :=
  anyC (fun x => nsat V x m t kk M t2 w D) (cube l)

theorem len_gen (m t kk M : Nat) (hM : M ≤ (k m + 1) ^ kk) (f : List Bool → Bool) (s : List Bool) :
    (nwD f (tkL M (desC m t kk)) s).length = M := by
  rw [len_nwD]
  exact len_tkL M (desC m t kk) (by rw [len_desC]; exact hM)

theorem scan_rej_all (m t kk M : Nat) (hM : M ≤ (k m + 1) ^ kk) (D : AF)
    (hc : cntT (fun L => evA (asgB L) D) (cube M) = 0) (f : List Bool → Bool) :
    scanB (nwD f (tkL M (desC m t kk))) D (2 * ((k m + 1) * 2 ^ (t + 1))) = false :=
  scan_unsat _ D _ M (len_gen m t kk M hM f) hc

theorem nsat_rej_all (V : List Bool → List Bool → Bool) (x : List Bool) (m t kk M t2 w : Nat)
    (hM : M ≤ (k m + 1) ^ kk) (D : AF) (hc : cntT (fun L => evA (asgB L) D) (cube M) = 0) :
    nsat V x m t kk M t2 w D = false := by
  unfold nsat
  refine anyC_false _ (fun y0 => ?_) _
  show (V x y0 && _) = false
  rw [scan_rej_all m t kk M hM D hc]
  cases V x y0 <;> rfl

/-- **Rejection for every guessed instance, without hardness.** -/
theorem gap_rejG (V : List Bool → List Bool → Bool) (m t kk M t2 w l : Nat) (hM : M ≤ (k m + 1) ^ kk) (D : AF)
    (hc : cntT (fun L => evA (asgB L) D) (cube M) = 0) : nsatG V m t kk M t2 w l D = false :=
  anyC_false _ (fun x => nsat_rej_all V x m t kk M t2 w hM D hc) _

/-- **Acceptance from one instance of length l with no easy witness.** -/
theorem gap_accG (V : List Bool → List Bool → Bool) (x : List Bool) (l : Nat) (hx : x.length = l)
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
    (y0 : List Bool) (hy : y0.length = 2 ^ w) (hV : V x y0 = true)
    (hh : 2 ^ M ≤ 2 * cntT (fun L => evA (asgB L) D) (cube M))
    (hs : 2 * (M * d) < 2 ^ (2 * ((k m + 1) * 2 ^ (t + 1))) * 2 ^ M) : nsatG V m t kk M t2 w l D = true := by
  have h1 := anyC_cube x (fun x => nsat V x m t kk M t2 w D)
    (gap_acc V x m t kk M d Mm D hp hT hM hD w t2 μ e ht2 hme hn hd Mh S L dd Fb B hFb hB hall hE y0 hy hV hh hs)
  rw [hx] at h1
  exact h1

end LibAccGapScanG

#print axioms LibAccGapScanG.anyC_false
#print axioms LibAccGapScanG.len_gen
#print axioms LibAccGapScanG.scan_rej_all
#print axioms LibAccGapScanG.nsat_rej_all
#print axioms LibAccGapScanG.gap_rejG
#print axioms LibAccGapScanG.gap_accG
