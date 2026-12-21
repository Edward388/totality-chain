/-
  lib/acc/AccScanHard.lean — T46 shared library, P vs NP cell 4 (A3-EW), np_block attack (alpha): the seed scan with
  the explicit hard function. For a test D with moduli ≤ Mm, the scan over the prefix of the concatenated design
  built from hardF (code length bound W = 3·S + L with S, L the size and leaf bounds of the reconstruction) is false on
  unsatisfiable D and true on D satisfied by half of the words, under arithmetic conditions on the parameters only
  (the tail-count condition hsmall, the agreement threshold hK, and 2·(M·d) < 2^r·2^M). So gap satisfiability for the
  class is decided by an explicit procedure; its running time is the cost of computing hardF's table plus 2^r
  evaluations of D.
    scan_hard
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccHardF

namespace LibAccScanHard
open Found.Pnp815 LibAccEwAF2 LibAccAFSubst LibAccModelTr LibAccTailCount LibAccHardExists LibAccHardF
open LibAccSmallBias LibAccEwSplit LibAccEwHit LibAccEwProb LibAccEwAvg LibAccPrgNextBit LibAccNWDesThm
open LibAccConcatPrefix LibAccConcatHit LibAccScan LibAccLvRecon LibEulerCrit LibZp LibFFInst

/-- **Gap satisfiability by the scan with the explicit hard function.** -/
theorem scan_hard (m t kk M d Mm K J a b : Nat) (D : AF) (hp : Prime1 (k m)) (hT : k m + 1 ≤ 2 ^ (t + 1))
    (hM : M ≤ (k m + 1) ^ kk) (hD : ModLe Mm D) (hab : a ≤ b)
    (hKJ : K + J = 2 ^ ((k m + 1) * 2 ^ (t + 1)))
    (hsmall : ((k m + 1) * 2 ^ (t + 1) + 1 + Mm + 5) ^
        (3 * (szA D + 1 + lvA D * (2 ^ (2 ^ t * (k m + 1 + kk)) * (1 + 2 ^ t * (k m + 1 + kk)) + 1) + 1) +
          lvA D * (2 ^ (2 ^ t * (k m + 1 + kk)) * (2 ^ t * (k m + 1 + kk)))) *
        (a + b) ^ (2 ^ ((k m + 1) * 2 ^ (t + 1))) <
      2 ^ (2 ^ ((k m + 1) * 2 ^ (t + 1))) * (b ^ K * a ^ J))
    (hK : 2 ^ (2 * ((k m + 1) * 2 ^ (t + 1))) * 2 ^ M * 2 * K ≤
      2 ^ ((k m + 1) * 2 ^ (t + 1)) * (2 ^ (2 * ((k m + 1) * 2 ^ (t + 1))) * 2 ^ M + 2 * d)) :
    let f := hardF ((k m + 1) * 2 ^ (t + 1)) Mm
      (3 * (szA D + 1 + lvA D * (2 ^ (2 ^ t * (k m + 1 + kk)) * (1 + 2 ^ t * (k m + 1 + kk)) + 1) + 1) +
        lvA D * (2 ^ (2 ^ t * (k m + 1 + kk)) * (2 ^ t * (k m + 1 + kk)))) K
    (cntT (fun L => evA (asgB L) D) (cube M) = 0 →
      scanB (nwD f (tkL M (desC m t kk))) D (2 * ((k m + 1) * 2 ^ (t + 1))) = false) ∧
    (2 ^ M ≤ 2 * cntT (fun L => evA (asgB L) D) (cube M) →
      2 * (M * d) < 2 ^ (2 * ((k m + 1) * 2 ^ (t + 1))) * 2 ^ M →
      scanB (nwD f (tkL M (desC m t kk))) D (2 * ((k m + 1) * 2 ^ (t + 1))) = true) := by
  intro f
  have hs := scan_prefix_lv m t kk M hp hT hM d f D
  refine ⟨hs.1, fun hdense hd => hs.2 hdense hd (fun F hsz hlv _ hmod => ?_)⟩
  have hfar := hardF_far ((k m + 1) * 2 ^ (t + 1)) Mm
    (3 * (szA D + 1 + lvA D * (2 ^ (2 ^ t * (k m + 1 + kk)) * (1 + 2 ^ t * (k m + 1 + kk)) + 1) + 1) +
      lvA D * (2 ^ (2 ^ t * (k m + 1 + kk)) * (2 ^ t * (k m + 1 + kk)))) K J a b hab hKJ hsmall F (hmod Mm hD)
    (Nat.add_le_add (Nat.mul_le_mul_left 3 hsz) hlv)
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_lt hfar)) hK

end LibAccScanHard

#print axioms LibAccScanHard.scan_hard
