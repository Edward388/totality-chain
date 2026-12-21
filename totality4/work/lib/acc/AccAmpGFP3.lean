/-
  lib/acc/AccAmpGFP3.lean — T46 shared library, P vs NP cell 4 (A3-EW), amplification over GF(2^f) with f fixed by the
  scan frame: for q = (k m + 1)·2^(t+1) take f = t2 + 1 = (k m + 1)·2^t, so q = 2f and the field, table and seed
  sizes all follow from m and t; the remaining choices are μ + e = 2·t2 + 1 and 2·n·4^μ ≤ 2^(t2+1) (scan_amp_gfp3).
    q_split, scan_amp_gfp3
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccLDecodeCost

namespace LibAccAmpGFP3
open Found.Pnp815 LibAccEwAF2 LibAccAFSubst LibAccModelTr LibAccTailCount LibAccHardExists LibAccHardF
open LibAccSmallBias LibAccEwSplit LibAccEwHit LibAccEwProb LibAccEwAvg LibAccPrgNextBit LibAccNWDesThm
open LibAccConcatPrefix LibAccConcatHit LibAccScan LibAccLvRecon LibEulerCrit LibZp LibFFInst
open LibAccAmpScan LibAccAmpG LibAccAmpGF LibAccTailParam LibAccAmpGFP2

theorem q_split (K t t2 : Nat) (h : t2 + 1 = K * 2 ^ t) : K * 2 ^ (t + 1) = (t2 + 1) + t2 + 1 := by
  have e : K * 2 ^ (t + 1) = 2 * (K * 2 ^ t) := by
    show K * (2 ^ t * 2) = 2 * (K * 2 ^ t)
    generalize 2 ^ t = a; lib_nat
  rw [e, ← h]; lib_nat

/-- **The GF(2^f) seed scan with f fixed by the frame.** -/
theorem scan_amp_gfp3 (m t kk M d Mm : Nat) (D : AF) (hp : Prime1 (k m)) (hT : k m + 1 ≤ 2 ^ (t + 1))
    (hM : M ≤ (k m + 1) ^ kk) (hD : ModLe Mm D)
    (n t2 μ e : Nat) (ht2 : t2 + 1 = (k m + 1) * 2 ^ t) (hme : μ + e = (t2 + 1) + t2)
    (hn : 2 * n * (2 ^ μ * 2 ^ μ) ≤ 2 ^ (t2 + 1)) (y0 : List Bool) (hy : y0.length = n)
    (hNo : ∀ G : AF, ModLe Mm G → 3 * szA G + lvA G ≤ Wsc m t kk D →
      AdvDetG (gfF (t2 + 1)) t2 n ((k m + 1) * 2 ^ (t + 1)) (2 ^ (t2 + 1) * 2 ^ t2 + 2 ^ e) G y0 → False)
    (hd : 2 ^ ((k m + 1) * 2 ^ (t + 1)) * 2 ^ M * 2 ^ e ≤ d) :
    let fT := lookT (cube ((k m + 1) * 2 ^ (t + 1))) (encAG (gfF (t2 + 1)) t2 y0)
    (cntT (fun L => evA (asgB L) D) (cube M) = 0 →
      scanB (nwD fT (tkL M (desC m t kk))) D (2 * ((k m + 1) * 2 ^ (t + 1))) = false) ∧
    (2 ^ M ≤ 2 * cntT (fun L => evA (asgB L) D) (cube M) →
      2 * (M * d) < 2 ^ (2 * ((k m + 1) * 2 ^ (t + 1))) * 2 ^ M →
      scanB (nwD fT (tkL M (desC m t kk))) D (2 * ((k m + 1) * 2 ^ (t + 1))) = true) :=
  scan_amp_gfp2 m t kk M d Mm D hp hT hM hD (t2 + 1) n t2 μ e (Nat.succ_le_succ (Nat.zero_le t2)) (Nat.le_refl _)
    hme hn (q_split (k m + 1) t t2 ht2) y0 hy hNo hd

end LibAccAmpGFP3

#print axioms LibAccAmpGFP3.q_split
#print axioms LibAccAmpGFP3.scan_amp_gfp3
