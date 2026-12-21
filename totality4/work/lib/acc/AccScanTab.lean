/-
  lib/acc/AccScanTab.lean — T46 shared library, P vs NP cell 4 (A3-EW), np_block attack (alpha): the seed scan with a
  guessed table. For any word y of length 2^q whose function lookT (cube q) y agrees with every formula of moduli ≤ Mm
  and code length ≤ W in fewer than K places (approximate hardness, the form the reconstruction needs), the scan over
  the prefix of the concatenated design built from y decides gap satisfiability (false on unsatisfiable tests, true on
  tests satisfied by half of the words) under the same arithmetic conditions as scan_hard. This is the form used when
  the table is guessed (easy-witness frame) instead of computed.
    scan_tab
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccTailParam

namespace LibAccScanTab
open Found.Pnp815 LibAccEwAF2 LibAccAFSubst LibAccModelTr LibAccTailCount LibAccHardExists LibAccHardF
open LibAccSmallBias LibAccEwSplit LibAccEwHit LibAccEwProb LibAccEwAvg LibAccPrgNextBit LibAccNWDesThm
open LibAccConcatPrefix LibAccConcatHit LibAccScan LibAccLvRecon LibEulerCrit LibZp LibFFInst

/-- **Gap satisfiability by the scan with a guessed approximately hard table.** -/
theorem scan_tab (m t kk M d Mm K : Nat) (D : AF) (y : List Bool) (hp : Prime1 (k m)) (hT : k m + 1 ≤ 2 ^ (t + 1))
    (hM : M ≤ (k m + 1) ^ kk) (hD : ModLe Mm D)
    (hfar : ∀ F : AF, ModLe Mm F →
      3 * szA F + lvA F ≤ 3 * (szA D + 1 + lvA D * (2 ^ (2 ^ t * (k m + 1 + kk)) * (1 + 2 ^ t * (k m + 1 + kk)) + 1) + 1) +
        lvA D * (2 ^ (2 ^ t * (k m + 1 + kk)) * (2 ^ t * (k m + 1 + kk))) →
      cntT (fun z => beq' (evA (asgB z) F) (lookT (cube ((k m + 1) * 2 ^ (t + 1))) y z)) (cube ((k m + 1) * 2 ^ (t + 1))) < K)
    (hK : 2 ^ (2 * ((k m + 1) * 2 ^ (t + 1))) * 2 ^ M * 2 * K ≤
      2 ^ ((k m + 1) * 2 ^ (t + 1)) * (2 ^ (2 * ((k m + 1) * 2 ^ (t + 1))) * 2 ^ M + 2 * d)) :
    let f := lookT (cube ((k m + 1) * 2 ^ (t + 1))) y
    (cntT (fun L => evA (asgB L) D) (cube M) = 0 →
      scanB (nwD f (tkL M (desC m t kk))) D (2 * ((k m + 1) * 2 ^ (t + 1))) = false) ∧
    (2 ^ M ≤ 2 * cntT (fun L => evA (asgB L) D) (cube M) →
      2 * (M * d) < 2 ^ (2 * ((k m + 1) * 2 ^ (t + 1))) * 2 ^ M →
      scanB (nwD f (tkL M (desC m t kk))) D (2 * ((k m + 1) * 2 ^ (t + 1))) = true) := by
  intro f
  have hs := scan_prefix_lv m t kk M hp hT hM d f D
  refine ⟨hs.1, fun hdense hd => hs.2 hdense hd (fun F hsz hlv _ hmod => ?_)⟩
  have hf := hfar F (hmod Mm hD) (Nat.add_le_add (Nat.mul_le_mul_left 3 hsz) hlv)
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_lt hf)) hK

end LibAccScanTab

#print axioms LibAccScanTab.scan_tab
