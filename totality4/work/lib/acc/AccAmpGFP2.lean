/-
  lib/acc/AccAmpGFP2.lean — T46 shared library, P vs NP cell 4 (A3-EW), amplification over GF(2^f): the scan_tab
  density condition hK of scan_amp_gfp follows from d ≥ 2^q·2^M·2^e (scan_amp_gfp2).
    scan_amp_gfp2
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccAmpGFP

namespace LibAccAmpGFP2
open Found.Pnp815 LibAccEwAF2 LibAccAFSubst LibAccModelTr LibAccTailCount LibAccHardExists LibAccHardF
open LibAccSmallBias LibAccEwSplit LibAccEwHit LibAccEwProb LibAccEwAvg LibAccPrgNextBit LibAccNWDesThm
open LibAccConcatPrefix LibAccConcatHit LibAccScan LibAccLvRecon LibEulerCrit LibZp LibFFInst
open LibAccAmpScan LibAccAmpG LibAccAmpGF LibAccTailParam LibAccAmpGFP

/-- **Exponent form with the density bound d ≥ 2^q·2^M·2^e.** -/
theorem scan_amp_gfp2 (m t kk M d Mm : Nat) (D : AF) (hp : Prime1 (k m)) (hT : k m + 1 ≤ 2 ^ (t + 1))
    (hM : M ≤ (k m + 1) ^ kk) (hD : ModLe Mm D)
    (f n t2 μ e : Nat) (hf : 1 ≤ f) (hft : f ≤ t2 + 1) (hme : μ + e = f + t2) (hn : 2 * n * (2 ^ μ * 2 ^ μ) ≤ 2 ^ f)
    (hq : (k m + 1) * 2 ^ (t + 1) = f + t2 + 1) (y0 : List Bool) (hy : y0.length = n)
    (hNo : ∀ G : AF, ModLe Mm G → 3 * szA G + lvA G ≤ Wsc m t kk D →
      AdvDetG (gfF f) t2 n ((k m + 1) * 2 ^ (t + 1)) (2 ^ f * 2 ^ t2 + 2 ^ e) G y0 → False)
    (hd : 2 ^ ((k m + 1) * 2 ^ (t + 1)) * 2 ^ M * 2 ^ e ≤ d) :
    let fT := lookT (cube ((k m + 1) * 2 ^ (t + 1))) (encAG (gfF f) t2 y0)
    (cntT (fun L => evA (asgB L) D) (cube M) = 0 →
      scanB (nwD fT (tkL M (desC m t kk))) D (2 * ((k m + 1) * 2 ^ (t + 1))) = false) ∧
    (2 ^ M ≤ 2 * cntT (fun L => evA (asgB L) D) (cube M) →
      2 * (M * d) < 2 ^ (2 * ((k m + 1) * 2 ^ (t + 1))) * 2 ^ M →
      scanB (nwD fT (tkL M (desC m t kk))) D (2 * ((k m + 1) * 2 ^ (t + 1))) = true) := by
  have hq' : 2 ^ ((k m + 1) * 2 ^ (t + 1)) = 2 * (2 ^ f * 2 ^ t2) := by
    rw [hq, pw_add, pw_add]
    show 2 ^ f * 2 ^ t2 * (1 * 2) = _
    generalize 2 ^ f = a; generalize 2 ^ t2 = b; lib_nat
  have h2q : 2 ^ (2 * ((k m + 1) * 2 ^ (t + 1))) = 2 ^ ((k m + 1) * 2 ^ (t + 1)) * 2 ^ ((k m + 1) * 2 ^ (t + 1)) := by
    rw [← pw_add]; exact congrArg (2 ^ ·) (by generalize (k m + 1) * 2 ^ (t + 1) = Q; lib_nat)
  refine scan_amp_gfp m t kk M d Mm D hp hT hM hD f n t2 μ e hf hft hme hn hq y0 hy hNo ?_
  rw [h2q]
  generalize hX : 2 ^ ((k m + 1) * 2 ^ (t + 1)) = X at hq' hd ⊢
  generalize 2 ^ f * 2 ^ t2 = H at hq' ⊢
  generalize 2 ^ M = Y at hd ⊢
  generalize 2 ^ e = E at hd ⊢
  have e1 : X * X * Y * 2 * (H + E) = X * X * Y * (2 * H) + 2 * X * (X * Y * E) := by lib_nat
  have e2 : X * (X * X * Y + 2 * d) = X * X * Y * X + 2 * X * d := by lib_nat
  rw [e1, e2, ← hq']
  exact Nat.add_le_add_left (Nat.mul_le_mul (Nat.le_refl _) hd) _

end LibAccAmpGFP2

#print axioms LibAccAmpGFP2.scan_amp_gfp2
