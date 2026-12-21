/-
  lib/acc/AccAmpWit.lean — T46 shared library, P vs NP cell 4 (A3-EW), amplification at the level of witnesses:
  EasyAdvG V F t2 n q W Mm K x says some witness y0 of x (|y0| = n, V x y0 = true) has a formula G of weight ≤ W
  with the advice condition AdvDetG F t2 n q K G y0. When x has no such witness, every witness gives the refutation
  hNo of scan_amp_gfp3 (wit_noadv) and the GF(2^f) seed scan built from it decides gap satisfiability
  (scan_wit_amp).
    EasyAdvG, wit_noadv, scan_wit_amp
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccAmpGFP3

namespace LibAccAmpWit
open Found.Pnp815 LibAccEwAF2 LibAccAFSubst LibAccModelTr LibAccTailCount LibAccHardExists LibAccHardF
open LibAccSmallBias LibAccEwSplit LibAccEwHit LibAccEwProb LibAccEwAvg LibAccPrgNextBit LibAccNWDesThm
open LibAccConcatPrefix LibAccConcatHit LibAccScan LibAccLvRecon LibEulerCrit LibZp LibFFInst
open LibAccAmpScan LibAccAmpG LibAccAmpGF LibAccAmpGFP3 LibAccFieldTable LibKumTower

/-- Some witness of x has a small formula whose agreement with its code, plus advice, determines it. -/
def EasyAdvG {R : Type} (V : List Bool → List Bool → Bool) (F : FFData R) (t2 n q W Mm K : Nat) (x : List Bool) : Prop :=
  ∃ y0 : List Bool, y0.length = n ∧ V x y0 = true ∧ ∃ G : AF, ModLe Mm G ∧ 3 * szA G + lvA G ≤ W ∧
    AdvDetG F t2 n q K G y0

theorem wit_noadv {R : Type} (V : List Bool → List Bool → Bool) (F : FFData R) (t2 n q W Mm K : Nat) (x y0 : List Bool)
    (hy : y0.length = n) (hV : V x y0 = true) (hne : ¬ EasyAdvG V F t2 n q W Mm K x) :
    ∀ G : AF, ModLe Mm G → 3 * szA G + lvA G ≤ W → AdvDetG F t2 n q K G y0 → False :=
  fun G hM hW hA => hne ⟨y0, hy, hV, G, hM, hW, hA⟩

/-- **The seed scan built from any witness of an x without advice-easy witnesses.** -/
theorem scan_wit_amp (V : List Bool → List Bool → Bool) (x y0 : List Bool)
    (m t kk M d Mm : Nat) (D : AF) (hp : Prime1 (k m)) (hT : k m + 1 ≤ 2 ^ (t + 1))
    (hM : M ≤ (k m + 1) ^ kk) (hD : ModLe Mm D)
    (n t2 μ e : Nat) (ht2 : t2 + 1 = (k m + 1) * 2 ^ t) (hme : μ + e = (t2 + 1) + t2)
    (hn : 2 * n * (2 ^ μ * 2 ^ μ) ≤ 2 ^ (t2 + 1)) (hy : y0.length = n) (hV : V x y0 = true)
    (hne : ¬ EasyAdvG V (gfF (t2 + 1)) t2 n ((k m + 1) * 2 ^ (t + 1)) (Wsc m t kk D) Mm
      (2 ^ (t2 + 1) * 2 ^ t2 + 2 ^ e) x)
    (hd : 2 ^ ((k m + 1) * 2 ^ (t + 1)) * 2 ^ M * 2 ^ e ≤ d) :
    let fT := lookT (cube ((k m + 1) * 2 ^ (t + 1))) (encAG (gfF (t2 + 1)) t2 y0)
    (cntT (fun L => evA (asgB L) D) (cube M) = 0 →
      scanB (nwD fT (tkL M (desC m t kk))) D (2 * ((k m + 1) * 2 ^ (t + 1))) = false) ∧
    (2 ^ M ≤ 2 * cntT (fun L => evA (asgB L) D) (cube M) →
      2 * (M * d) < 2 ^ (2 * ((k m + 1) * 2 ^ (t + 1))) * 2 ^ M →
      scanB (nwD fT (tkL M (desC m t kk))) D (2 * ((k m + 1) * 2 ^ (t + 1))) = true) :=
  scan_amp_gfp3 m t kk M d Mm D hp hT hM hD n t2 μ e ht2 hme hn y0 hy
    (wit_noadv V _ t2 n _ _ Mm _ x y0 hy hV hne) hd

end LibAccAmpWit

#print axioms LibAccAmpWit.wit_noadv
#print axioms LibAccAmpWit.scan_wit_amp
