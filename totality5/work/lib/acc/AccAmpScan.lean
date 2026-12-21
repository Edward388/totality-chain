/-
  lib/acc/AccAmpScan.lean — T46 shared library, P vs NP cell 4 (A3-EW), amplification (II) inside the seed scan. Put
  the encoded witness encAR (k m2) R t2 y0 as the hard table of the scan frame (table length 2^q, q = (k m + 1)·2^(t+1),
  2^q = 2·R·2^t2). If no small formula F (the size class of scan_tab) admits advice determining y0 (AdvDet: positions
  A with (|A|+1)·n ≤ R under which y0 is the unique n-bit candidate agreeing with F in R·2^t2 + d2 places), then the
  scan decides gap satisfiability (scan_amp). Window 5 refutes AdvDet from the ACC hypothesis applied to the NP
  language of advice-determined witnesses and the exact hardness of every witness.
    AdvDet, Wsc, scan_amp
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccAmpLink
import lib.acc.AccScanTab

namespace LibAccAmpScan
open Found.Pnp815 LibAccEwAF2 LibAccAFSubst LibAccModelTr LibAccTailCount LibAccHardExists LibAccHardF
open LibAccSmallBias LibAccEwSplit LibAccEwHit LibAccEwProb LibAccEwAvg LibAccPrgNextBit LibAccNWDesThm
open LibAccConcatPrefix LibAccConcatHit LibAccScan LibAccLvRecon LibEulerCrit LibZp LibFFInst
open LibAccAdvice LibAccAmpR LibAccAmpLink LibAccScanTab

/-- Advice positions determining y0 among the candidates of F. -/
def AdvDet (m2 R t2 n q K : Nat) (F : AF) (y0 : List Bool) : Prop :=
  ∃ A : List Nat, (A.length + 1) * n ≤ R ∧
    ∀ z, z.length = n → K ≤ cntT (fun w => beq' (evA (asgB w) F) (lookT (cube q) (encAR (k m2) R t2 z) w)) (cube q) →
      agreeOn A y0 z = true → z = y0

/-- The size class of the scan frame. -/
def Wsc (m t kk : Nat) (D : AF) : Nat :=
  3 * (szA D + 1 + lvA D * (2 ^ (2 ^ t * (k m + 1 + kk)) * (1 + 2 ^ t * (k m + 1 + kk)) + 1) + 1) +
    lvA D * (2 ^ (2 ^ t * (k m + 1 + kk)) * (2 ^ t * (k m + 1 + kk)))

/-- **The scan with the encoded witness decides gap satisfiability unless advice determines the witness.** -/
theorem scan_amp (m t kk M d Mm : Nat) (D : AF) (hp : Prime1 (k m)) (hT : k m + 1 ≤ 2 ^ (t + 1))
    (hM : M ≤ (k m + 1) ^ kk) (hD : ModLe Mm D)
    (m2 n R t2 c d2 : Nat) (hp2 : Prime1 (k m2)) (hK2 : 2 ≤ k m2 + 1) (hR : R ≤ k m2 + 1)
    (hT2 : k m2 + 1 ≤ 2 ^ (t2 + 1)) (hcd : R * 2 ^ t2 = c * d2) (hc : 1 ≤ c) (hRn : 2 * n * (c * c) ≤ R)
    (hq : 2 ^ ((k m + 1) * 2 ^ (t + 1)) = 2 * (R * 2 ^ t2)) (y0 : List Bool) (hy : y0.length = n)
    (hNo : ∀ F : AF, ModLe Mm F → 3 * szA F + lvA F ≤ Wsc m t kk D →
      AdvDet m2 R t2 n ((k m + 1) * 2 ^ (t + 1)) (R * 2 ^ t2 + d2) F y0 → False)
    (hK : 2 ^ (2 * ((k m + 1) * 2 ^ (t + 1))) * 2 ^ M * 2 * (R * 2 ^ t2 + d2) ≤
      2 ^ ((k m + 1) * 2 ^ (t + 1)) * (2 ^ (2 * ((k m + 1) * 2 ^ (t + 1))) * 2 ^ M + 2 * d)) :
    let f := lookT (cube ((k m + 1) * 2 ^ (t + 1))) (encAR (k m2) R t2 y0)
    (cntT (fun L => evA (asgB L) D) (cube M) = 0 →
      scanB (nwD f (tkL M (desC m t kk))) D (2 * ((k m + 1) * 2 ^ (t + 1))) = false) ∧
    (2 ^ M ≤ 2 * cntT (fun L => evA (asgB L) D) (cube M) →
      2 * (M * d) < 2 ^ (2 * ((k m + 1) * 2 ^ (t + 1))) * 2 ^ M →
      scanB (nwD f (tkL M (desC m t kk))) D (2 * ((k m + 1) * 2 ^ (t + 1))) = true) := by
  refine scan_tab m t kk M d Mm (R * 2 ^ t2 + d2) D (encAR (k m2) R t2 y0) hp hT hM hD ?_ hK
  intro F hMF hW
  match Nat.decLt (cntT (fun z => beq' (evA (asgB z) F) (lookT (cube ((k m + 1) * 2 ^ (t + 1))) (encAR (k m2) R t2 y0) z))
      (cube ((k m + 1) * 2 ^ (t + 1)))) (R * 2 ^ t2 + d2) with
  | isTrue h => exact h
  | isFalse h =>
    exact absurd (amp_link m2 hp2 hK2 n R t2 c d2 _ hR hT2 hcd hc hRn hq F y0 hy (Nat.ge_of_not_lt h))
      (hNo F hMF hW)

end LibAccAmpScan

#print axioms LibAccAmpScan.scan_amp
