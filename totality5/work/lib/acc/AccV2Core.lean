/-
  lib/acc/AccV2Core.lean — T46 shared library, P vs NP cell 4 (A3-EW), amplification: the core of the second
  verifier of the final algorithm. v2 first runs the deterministic search findH at length l; on a found hard x it
  runs the gap UNSAT test nunsat on the test formula Dz z. With a reduction Dz that is unsatisfiable on yes
  instances (hyes) and at least half satisfied on no instances (hno), v2 accepts every yes instance z (v2_yes,
  no hardness used) and rejects every no instance (v2_no, using the small-formula hypothesis at the found x).
    v2, v2_yes, v2_no
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFindHard

namespace LibAccV2Core
open Found.Pnp815 LibAccEwAF2 LibAccAFSubst LibAccModelTr LibAccTailCount LibAccHardExists LibAccHardF
open LibAccSmallBias LibAccEwSplit LibAccEwHit LibAccEwProb LibAccEwAvg LibAccPrgNextBit LibAccNWDesThm
open LibAccConcatPrefix LibAccConcatHit LibAccScan LibAccLvRecon LibEulerCrit LibZp LibFFInst
open LibAccScanTab LibAccAmpScan LibAccAmpG LibAccAmpGF LibAccTailParam LibAccAmpGFP3 LibAccAdvEasy LibAccFieldTable
open LibKumTower LibAccAmpWitK LibAccEncLenA LibAccLEncT LibAccEasyL LibAccNoEasy LibAccEasyDec LibAccEncGBit
open LibAccClampV LibAccCell4Split LibAccGapScan
open LibAccGapScanG LibAccGapUnsat LibAccFindHard

/-- The second verifier: search a hard instance at length l, then the gap UNSAT test on Dz z. -/
def v2 (V : List Bool → List Bool → Bool) (l m t kk M t2 w Mh dd Fb B : Nat) (Dz : List Bool → AF) (z : List Bool) :
    Bool :=
  match findH V l w Mh dd Fb B with
  | none => false
  | some x => nunsat V x m t kk M t2 w (Dz z)

/-- **Yes instances are accepted** (the reduction makes Dz z unsatisfiable). -/
theorem v2_yes (V : List Bool → List Bool → Bool) (l m t kk M t2 w Mh dd Fb B : Nat) (Dz : List Bool → AF)
    (hM : M ≤ (k m + 1) ^ kk) (x : List Bool) (hx : findH V l w Mh dd Fb B = some x) (z : List Bool)
    (hc : cntT (fun L => evA (asgB L) (Dz z)) (cube M) = 0) : v2 V l m t kk M t2 w Mh dd Fb B Dz z = true := by
  unfold v2
  rw [hx]
  have ⟨_, ⟨y0, hy, hV⟩, _⟩ := findH_some V l w Mh dd Fb B x hx
  exact unsat_acc V x m t kk M t2 w hM (Dz z) hc y0 hy hV

/-- **No instances are rejected** (the reduction makes Dz z at least half satisfied). -/
theorem v2_no (V : List Bool → List Bool → Bool) (l : Nat) (Dz : List Bool → AF) (z : List Bool)
    (m t kk M d Mm : Nat) (hp : Prime1 (k m)) (hT : k m + 1 ≤ 2 ^ (t + 1))
    (hM : M ≤ (k m + 1) ^ kk) (hD : ModLe Mm (Dz z))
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
    (hh : 2 ^ M ≤ 2 * cntT (fun L => evA (asgB L) (Dz z)) (cube M))
    (hs : 2 * (M * d) < 2 ^ (2 * ((k m + 1) * 2 ^ (t + 1))) * 2 ^ M) :
    v2 V l m t kk M t2 w Mh dd Fb B Dz z = false := by
  unfold v2
  cases hx : findH V l w Mh dd Fb B with
  | none => rfl
  | some x =>
    have ⟨_, _, hE⟩ := findH_some V l w Mh dd Fb B x hx
    exact unsat_rej_all V x m t kk M d Mm (Dz z) hp hT hM hD w t2 μ e ht2 hme hn hd Mh S L dd Fb B hFb hB hall hE hh hs

end LibAccV2Core

#print axioms LibAccV2Core.v2_yes
#print axioms LibAccV2Core.v2_no
