/-
  lib/acc/AccAmpGF.lean — T46 shared library, P vs NP cell 4 (A3-EW), amplification over GF(2^f). gfF f is the field
  of size 2^f built by AccFieldTowerD (ffD over the prime 2), so the encoded table has length 2·2^f·2^t, a power of
  two, with no prime in an interval needed (gf_size). scan_amp_gf is scan_amp_g for this field with every size
  condition written with 2^f.
    gfF, gf_size, scan_amp_gf
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccAmpG
import lib.acc.AccFieldTowerD
import lib.acc.AccSymModel

namespace LibAccAmpGF
open Found.Pnp815 LibAccEwAF2 LibAccAFSubst LibAccModelTr LibAccTailCount LibAccHardExists LibAccHardF
open LibAccSmallBias LibAccEwSplit LibAccEwHit LibAccEwProb LibAccEwAvg LibAccPrgNextBit LibAccNWDesThm
open LibAccConcatPrefix LibAccConcatHit LibAccScan LibAccLvRecon LibEulerCrit LibZp LibFFInst
open LibAccAmpScan LibAccAmpG LibAccFieldTowerD LibKumTower LibKumTowerList

/-- The field with 2^f elements. -/
def gfF (f : Nat) : FFData (ffD 1 LibAccSymModel.prime1_one f).1 := (ffD 1 LibAccSymModel.prime1_one f).2

theorem gf_size (f : Nat) (hf : 1 ≤ f) : (gfF f).els.length = 2 ^ f := by
  have h := (ff_spec 1 (Nat.le_refl 1) LibAccSymModel.prime1_one f hf).2
  have h2 := len_units (gfF f)
  have h3 : usz (gfF f) + 1 = 2 ^ f := h
  exact h2.symm.trans h3

/-- **The scan with the witness encoded over GF(2^f).** -/
theorem scan_amp_gf (m t kk M d Mm : Nat) (D : AF) (hp : Prime1 (k m)) (hT : k m + 1 ≤ 2 ^ (t + 1))
    (hM : M ≤ (k m + 1) ^ kk) (hD : ModLe Mm D)
    (f n t2 c d2 : Nat) (hf : 1 ≤ f) (hT2 : 2 ^ f ≤ 2 ^ (t2 + 1)) (hcd : 2 ^ f * 2 ^ t2 = c * d2) (hc : 1 ≤ c)
    (hRn : 2 * n * (c * c) ≤ 2 ^ f)
    (hq : 2 ^ ((k m + 1) * 2 ^ (t + 1)) = 2 * (2 ^ f * 2 ^ t2)) (y0 : List Bool) (hy : y0.length = n)
    (hNo : ∀ G : AF, ModLe Mm G → 3 * szA G + lvA G ≤ Wsc m t kk D →
      AdvDetG (gfF f) t2 n ((k m + 1) * 2 ^ (t + 1)) (2 ^ f * 2 ^ t2 + d2) G y0 → False)
    (hK : 2 ^ (2 * ((k m + 1) * 2 ^ (t + 1))) * 2 ^ M * 2 * (2 ^ f * 2 ^ t2 + d2) ≤
      2 ^ ((k m + 1) * 2 ^ (t + 1)) * (2 ^ (2 * ((k m + 1) * 2 ^ (t + 1))) * 2 ^ M + 2 * d)) :
    let fT := lookT (cube ((k m + 1) * 2 ^ (t + 1))) (encAG (gfF f) t2 y0)
    (cntT (fun L => evA (asgB L) D) (cube M) = 0 →
      scanB (nwD fT (tkL M (desC m t kk))) D (2 * ((k m + 1) * 2 ^ (t + 1))) = false) ∧
    (2 ^ M ≤ 2 * cntT (fun L => evA (asgB L) D) (cube M) →
      2 * (M * d) < 2 ^ (2 * ((k m + 1) * 2 ^ (t + 1))) * 2 ^ M →
      scanB (nwD fT (tkL M (desC m t kk))) D (2 * ((k m + 1) * 2 ^ (t + 1))) = true) := by
  have hs := gf_size f hf
  rw [← hs] at hT2 hcd hRn hq hNo hK
  exact scan_amp_g (gfF f) m t kk M d Mm D hp hT hM hD n t2 c d2 hT2 hcd hc hRn hq y0 hy hNo hK

end LibAccAmpGF

#print axioms LibAccAmpGF.gf_size
#print axioms LibAccAmpGF.scan_amp_gf
