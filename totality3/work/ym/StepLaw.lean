/-
  ym/StepLaw — T45, CL1-b3, step 4b, route 3, step 3-5b1g: the gain of the flux ratio as one inequality for all couplings and all steps.
  When the sides are doubled the least classical action of the flux goes up, by about a constant over 4^k as measured on small boxes;
  multiplied by β this is a loss for the ratio.  The inequality here allows such a loss openly and asks for the factor μ from the rest.
    Law μ c0 r   (open)  if μ c ≤ r and the ratio of the box k ≥ 1 is at least c, then the ratio of the box k + 1 is at least
                 μ (1 − c0 β / 4^k) c, at every coupling; written without division.  No first step depending on the coupling is needed
    law_free     while 4^k ≤ c0 β the inequality holds for nothing: it only speaks about boxes that are large compared with √β
    law_scale    **Law gives GainScale κ r C** when (1 + κ) C + μ c0 ≤ μ C, so any μ > 1 gives a gain κ > 0 for a large enough C
    law_four     the case μ = 4, κ = 1, C = 2 c0
    law_one      Law with μ = 4 and LinkCell give OneCell
  Status: Law is not proved.  Its content is a bound on the fluctuations: μ has to be greater than 1 at all couplings at once.
  Lean 4 core only, no axioms.
-/
import ym.GainIff

namespace StepLaw

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing LimLe GSeq BoxDbl SideLim FluxSwap ClosedStep ClosedCyc ClosedOne StartSmall FluxGain GainIff
open TwistBox (St)
open SU2Char (cN)
open YMChain (Pos)

/-- 4^k as a rational number -/
def pf (k : Nat) : Q := cN ratR (4 ^ k)

/-- **the gain with an open classical loss, one inequality for all couplings and steps** (open) -/
def Law (μ c0 r : Q) : Prop := ∀ g : Q, ratO.le ratR.zero g → ∀ k, 1 ≤ k → ∀ c : Q, ratO.le ratR.zero c → ratO.le (ratR.mul μ c) r → Fl g k c →
  ∀ c' : Q, ratO.le (ratR.mul (pf k) c') (ratR.mul μ (ratR.mul (ratR.add (pf k) (ratR.neg (ratR.mul c0 (b2 g)))) c)) → Fl g (k + 1) c'

theorem pf_pos (k : Nat) : Pos ratR ratO (pf k) := ActLog.cN_pos _ (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le k)) (pow_ge k))

theorem pow_mono (k : Nat) : ∀ j, 4 ^ k ≤ 4 ^ (k + j)
  | 0 => Nat.le_refl _
  | j + 1 => by
    show 4 ^ k ≤ 4 ^ (k + j) * 4
    exact Nat.le_trans (pow_mono k j) (Nat.le_mul_of_pos_right _ (Nat.succ_pos 3))

/-- **on boxes that are small compared with √β there is nothing to prove** -/
theorem law_free (μ c0 g : Q) (hμ : ratO.le ratR.zero μ) (hg : ratO.le ratR.zero g) (k : Nat) (h : ratO.le (pf k) (ratR.mul c0 (b2 g)))
    (c : Q) (hc : ratO.le ratR.zero c) (c' : Q)
    (h' : ratO.le (ratR.mul (pf k) c') (ratR.mul μ (ratR.mul (ratR.add (pf k) (ratR.neg (ratR.mul c0 (b2 g)))) c))) : Fl g (k + 1) c' := by
  obtain ⟨e, he, f⟩ := fl_base g hg (k + 1) (Nat.succ_le_succ (Nat.zero_le _))
  refine fl_mono g hg (k + 1) (Nat.succ_le_succ (Nat.zero_le _)) _ _ (ratO.le_trans _ _ _ ?_ he.1) f
  have a := ratO.mul_nonneg _ _ hμ (ratO.mul_nonneg _ _ (UVRec.to_sub ratR ratO _ _ h) hc)
  have b := LimLe.add_nn _ _ a (UVRec.to_sub ratR ratO _ _ h')
  apply UVRec.of_sub ratR ratO
  apply B2Box.nn_cancel ratR ratO _ _ (pf_pos k)
  refine ratO.le_trans _ _ _ b (R2aAbs.leq ratR ratO _ _ ?_)
  generalize pf k = P
  generalize b2 g = B
  lib_ring

/-- **the inequality gives the gain with an explicit first step** -/
theorem law_scale (μ c0 κ r r' : Q) (C : Nat) (hC : 1 ≤ C) (hμ : ratO.le ratR.zero μ) (h0 : ratO.le ratR.zero c0) (hκ : ratO.le ratR.zero κ)
    (hr : ratO.le (ratR.mul μ r) r') (hl : ratO.le (ratR.add (ratR.mul (ratR.add ratR.one κ) (cN ratR C)) (ratR.mul μ c0)) (ratR.mul μ (cN ratR C)))
    (L : Law μ c0 r') : GainScale κ r C := fun g hg k0 h1 hs k hk c hc hcr f => by
  have cr : ratO.le c r := by
    refine ratO.le_trans _ _ _ (le_l c (ratR.mul κ c) (ratO.mul_nonneg _ _ hκ hc)) (ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) hcr)
    lib_ring
  refine L g hg k (Nat.le_trans h1 hk) c hc (ratO.le_trans _ _ _ (le_mulr _ _ _ hμ cr) hr) f _ ?_
  have pk : ratO.le (ratR.mul (cN ratR C) (b2 g)) (pf k) := by
    obtain ⟨j, hj⟩ := LibNatSub.le_ex hk
    refine ratO.le_trans _ _ _ hs (cn_mono _ _ ?_)
    rw [hj]
    exact pow_mono k0 j
  have a := ratO.mul_nonneg _ _ (pf_pos k).1 (UVRec.to_sub ratR ratO _ _ hl)
  have b := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ hμ h0) (UVRec.to_sub ratR ratO _ _ pk)
  have d := ratO.mul_nonneg _ _ (LimLe.add_nn _ _ a b) hc
  apply UVRec.of_sub ratR ratO
  apply B2Box.nn_cancel ratR ratO _ _ (ActLog.cN_pos C hC)
  refine ratO.le_trans _ _ _ d (R2aAbs.leq ratR ratO _ _ ?_)
  generalize pf k = P
  generalize b2 g = B
  generalize cN ratR C = q
  lib_ring

/-- the case μ = 4: the ratio doubles from 4^k ≥ 2 c0 β on -/
theorem law_four (n : Nat) (hn : 1 ≤ n) (r r' : Q) (hr : ratO.le (ratR.mul (cN ratR 4) r) r') (L : Law (cN ratR 4) (cN ratR n) r') : GainScale ratR.one r (2 * n) :=
  law_scale _ _ _ _ _ (2 * n) (Nat.le_trans hn (Nat.le_mul_of_pos_left n (Nat.succ_pos 1))) (B2Box.cN_nn ratR ratO one_nn 4) (B2Box.cN_nn ratR ratO one_nn n) one_nn hr
    (R2aAbs.leq ratR ratO _ _ (by
      rw [SU2CharExp.cN_mul]
      show ratR.add (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (ratR.add ratR.one (ratR.add ratR.one ratR.zero)) (cN ratR n)))
        (ratR.mul (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.zero)))) (cN ratR n))
        = ratR.mul (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.zero)))) (ratR.mul (ratR.add ratR.one (ratR.add ratR.one ratR.zero)) (cN ratR n))
      generalize cN ratR n = q
      lib_ring)) L

/-- **the inequality and the link give the condition on one box** -/
theorem law_one (n : Nat) (hn : 1 ≤ n) (r r' ρ : Q) (hr : ratO.le (ratR.mul (cN ratR 4) r) r') (hρ : ratO.le (ratR.mul (ratR.add ratR.one ratR.one) ρ) r)
    (L : Law (cN ratR 4) (cN ratR n) r') (H : LinkCell ρ) : OneCell :=
  cell_of ratR.one r ρ one_pos hρ (scale_cell _ _ _ (law_four n hn r r' hr L)) H

end StepLaw

#print axioms StepLaw.law_free
#print axioms StepLaw.law_scale
#print axioms StepLaw.law_four
#print axioms StepLaw.law_one
