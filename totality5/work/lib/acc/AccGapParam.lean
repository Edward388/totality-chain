/-
  lib/acc/AccGapParam.lean — T46 shared library, P vs NP cell 4 (A3-EW), amplification: the numeric hypotheses of
  the gap test are met by explicit parameters. With t2 + 1 = (k m + 1) 2^t, w + 2μ ≤ t2, μ + e = (t2 + 1) + t2,
  M < 2^μ and d = 2^q 2^M 2^e (q = (k m + 1) 2^(t+1)), the hypotheses hn, hd and hs of gap_acc / gap_accG hold
  (gap_param). So the gap test works for test formulas with up to 2^μ − 1 inputs while it scans only 2^(2q) seeds.
    pw2_mono, lt_mul_r, gap_hn, gap_hs, gap_param
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccGapScanG

namespace LibAccGapParam
open Found.Pnp815 LibAccEwAF2 LibAccAFSubst LibAccModelTr LibAccTailCount LibAccHardExists LibAccHardF
open LibAccSmallBias LibAccEwSplit LibAccEwHit LibAccEwProb LibAccEwAvg LibAccPrgNextBit LibAccNWDesThm
open LibAccConcatPrefix LibAccConcatHit LibAccScan LibAccLvRecon LibEulerCrit LibZp LibFFInst
open LibAccScanTab LibAccAmpScan LibAccAmpG LibAccAmpGF LibAccTailParam LibAccAmpGFP3 LibAccAdvEasy LibAccFieldTable
open LibKumTower LibAccAmpWitK LibAccEncLenA LibAccLEncT LibAccEasyL LibAccNoEasy LibAccEasyDec LibAccEncGBit
open LibAccClampV LibAccCell4Split LibAccGapScan

theorem pw2_mono (a : Nat) : ∀ c : Nat, 2 ^ a ≤ 2 ^ (a + c)
  | 0 => Nat.le_refl _
  | c + 1 => by
    show 2 ^ a ≤ 2 ^ (a + c) * 2
    have e : 2 ^ (a + c) * 2 = 2 ^ (a + c) + 2 ^ (a + c) := by generalize 2 ^ (a + c) = x; lib_nat
    rw [e]
    exact Nat.le_trans (pw2_mono a c) (Nat.le_add_right _ _)

theorem lt_mul_r {a b : Nat} (h : a < b) : ∀ c : Nat, 0 < c → a * c < b * c
  | 0, hc => absurd hc (Nat.lt_irrefl 0)
  | c + 1, _ => by
    show a * c + a < b * c + b
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_right c (Nat.le_of_lt h)) a)
      (Nat.add_lt_add_left h _)

theorem gap_hn (w μ t2 : Nat) (h : w + 2 * μ ≤ t2) : 2 * 2 ^ w * (2 ^ μ * 2 ^ μ) ≤ 2 ^ (t2 + 1) := by
  match Nat.le.dest h with
  | ⟨c, hc⟩ =>
    subst hc
    have e1 : 2 * 2 ^ w * (2 ^ μ * 2 ^ μ) = 2 ^ (w + 2 * μ + 1) := by
      rw [show w + 2 * μ + 1 = w + (μ + μ) + 1 by lib_nat, pw_add, pw_add, pw_add]
      show 2 * 2 ^ w * (2 ^ μ * 2 ^ μ) = 2 ^ w * (2 ^ μ * 2 ^ μ) * (1 * 2)
      generalize 2 ^ w = a; generalize 2 ^ μ = b; lib_nat
    rw [e1, show w + 2 * μ + c + 1 = (w + 2 * μ + 1) + c by lib_nat]
    exact pw2_mono _ c

theorem gap_hs (Q μ e M : Nat) (hQ : Q = μ + e + 1) (hM : M < 2 ^ μ) :
    2 * (M * (2 ^ Q * 2 ^ M * 2 ^ e)) < 2 ^ (2 * Q) * 2 ^ M := by
  have eQ : 2 ^ Q = 2 ^ μ * 2 ^ e * 2 := by rw [hQ, pw_add, pw_add]
  have e2 : 2 ^ (2 * Q) = 2 ^ Q * 2 ^ Q := by rw [show 2 * Q = Q + Q by lib_nat, pw_add]
  rw [e2]
  have pos : 0 < 2 * 2 ^ e * (2 ^ Q * 2 ^ M) :=
    Nat.mul_pos (Nat.mul_pos (Nat.succ_pos 1) (pw_pos 2 (Nat.le_succ 1) e))
      (Nat.mul_pos (pw_pos 2 (Nat.le_succ 1) Q) (pw_pos 2 (Nat.le_succ 1) M))
  have h := lt_mul_r hM _ pos
  have l1 : 2 * (M * (2 ^ Q * 2 ^ M * 2 ^ e)) = M * (2 * 2 ^ e * (2 ^ Q * 2 ^ M)) := by
    generalize 2 ^ Q = a; generalize 2 ^ M = b; generalize 2 ^ e = c; lib_nat
  have r1 : 2 ^ Q * 2 ^ Q * 2 ^ M = 2 ^ μ * (2 * 2 ^ e * (2 ^ Q * 2 ^ M)) := by
    rw [show 2 ^ Q * 2 ^ Q * 2 ^ M = 2 ^ Q * 2 ^ M * 2 ^ Q by
      generalize 2 ^ Q = a; generalize 2 ^ M = b; lib_nat]
    rw [eQ]
    generalize 2 ^ μ = a; generalize 2 ^ e = c; generalize 2 ^ M = b; lib_nat
  rw [l1, r1]
  exact h

/-- **Explicit parameters for the gap test.** -/
theorem gap_param (m t t2 w μ e M : Nat) (ht2 : t2 + 1 = (k m + 1) * 2 ^ t) (hw : w + 2 * μ ≤ t2)
    (hme : μ + e = (t2 + 1) + t2) (hM : M < 2 ^ μ) :
    2 * 2 ^ w * (2 ^ μ * 2 ^ μ) ≤ 2 ^ (t2 + 1) ∧
    2 ^ ((k m + 1) * 2 ^ (t + 1)) * 2 ^ M * 2 ^ e ≤ 2 ^ ((k m + 1) * 2 ^ (t + 1)) * 2 ^ M * 2 ^ e ∧
    2 * (M * (2 ^ ((k m + 1) * 2 ^ (t + 1)) * 2 ^ M * 2 ^ e)) <
      2 ^ (2 * ((k m + 1) * 2 ^ (t + 1))) * 2 ^ M :=
  ⟨gap_hn w μ t2 hw, Nat.le_refl _,
    gap_hs _ μ e M (by rw [q_split (k m + 1) t t2 ht2, ← hme]) hM⟩

end LibAccGapParam

#print axioms LibAccGapParam.pw2_mono
#print axioms LibAccGapParam.lt_mul_r
#print axioms LibAccGapParam.gap_hn
#print axioms LibAccGapParam.gap_hs
#print axioms LibAccGapParam.gap_param
