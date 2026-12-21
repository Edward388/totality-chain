/-
  lib/acc/AccAmpGFP.lean — T46 shared library, P vs NP cell 4 (A3-EW), amplification over GF(2^f) with all sizes as
  exponents. Table length 2^q with q = f + t2 + 1, f ≤ t2 + 1, threshold 2^(f+t2) + 2^e with μ + e = f + t2 (an
  agreement fraction 1/2 + 2^(−μ−1)) and 2·n·4^μ ≤ 2^f: these discharge every size condition of scan_amp_gf
  (scan_amp_gfp). The advice length is then (|A|+1)·n ≤ 2^f.
    scan_amp_gfp
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccAmpGF

namespace LibAccAmpGFP
open Found.Pnp815 LibAccEwAF2 LibAccAFSubst LibAccModelTr LibAccTailCount LibAccHardExists LibAccHardF
open LibAccSmallBias LibAccEwSplit LibAccEwHit LibAccEwProb LibAccEwAvg LibAccPrgNextBit LibAccNWDesThm
open LibAccConcatPrefix LibAccConcatHit LibAccScan LibAccLvRecon LibEulerCrit LibZp LibFFInst
open LibAccAmpScan LibAccAmpG LibAccAmpGF LibAccTailParam

/-- **The scan with the GF(2^f)-encoded witness, exponent form.** -/
theorem scan_amp_gfp (m t kk M d Mm : Nat) (D : AF) (hp : Prime1 (k m)) (hT : k m + 1 ≤ 2 ^ (t + 1))
    (hM : M ≤ (k m + 1) ^ kk) (hD : ModLe Mm D)
    (f n t2 μ e : Nat) (hf : 1 ≤ f) (hft : f ≤ t2 + 1) (hme : μ + e = f + t2) (hn : 2 * n * (2 ^ μ * 2 ^ μ) ≤ 2 ^ f)
    (hq : (k m + 1) * 2 ^ (t + 1) = f + t2 + 1) (y0 : List Bool) (hy : y0.length = n)
    (hNo : ∀ G : AF, ModLe Mm G → 3 * szA G + lvA G ≤ Wsc m t kk D →
      AdvDetG (gfF f) t2 n ((k m + 1) * 2 ^ (t + 1)) (2 ^ f * 2 ^ t2 + 2 ^ e) G y0 → False)
    (hK : 2 ^ (2 * ((k m + 1) * 2 ^ (t + 1))) * 2 ^ M * 2 * (2 ^ f * 2 ^ t2 + 2 ^ e) ≤
      2 ^ ((k m + 1) * 2 ^ (t + 1)) * (2 ^ (2 * ((k m + 1) * 2 ^ (t + 1))) * 2 ^ M + 2 * d)) :
    let fT := lookT (cube ((k m + 1) * 2 ^ (t + 1))) (encAG (gfF f) t2 y0)
    (cntT (fun L => evA (asgB L) D) (cube M) = 0 →
      scanB (nwD fT (tkL M (desC m t kk))) D (2 * ((k m + 1) * 2 ^ (t + 1))) = false) ∧
    (2 ^ M ≤ 2 * cntT (fun L => evA (asgB L) D) (cube M) →
      2 * (M * d) < 2 ^ (2 * ((k m + 1) * 2 ^ (t + 1))) * 2 ^ M →
      scanB (nwD fT (tkL M (desC m t kk))) D (2 * ((k m + 1) * 2 ^ (t + 1))) = true) := by
  have hT2 : 2 ^ f ≤ 2 ^ (t2 + 1) := LibAccNWDnf.pw_mono f (t2 + 1) hft
  have hcd : 2 ^ f * 2 ^ t2 = 2 ^ μ * 2 ^ e := by rw [← pw_add, ← pw_add, hme]
  have hc : 1 ≤ 2 ^ μ := pw_pos 2 (Nat.le_succ 1) μ
  have hq' : 2 ^ ((k m + 1) * 2 ^ (t + 1)) = 2 * (2 ^ f * 2 ^ t2) := by
    rw [hq, pw_add, pw_add]
    show 2 ^ f * 2 ^ t2 * (1 * 2) = _
    generalize 2 ^ f = a; generalize 2 ^ t2 = b; lib_nat
  exact scan_amp_gf m t kk M d Mm D hp hT hM hD f n t2 (2 ^ μ) (2 ^ e) hf hT2 hcd hc hn hq' y0 hy hNo hK

end LibAccAmpGFP

#print axioms LibAccAmpGFP.scan_amp_gfp
