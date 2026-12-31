/-
  ym/BandPlaq — T45, CL1-b3 (Band0, the change of the loss in β, step 47m-17k): the condition BandDer.MeanB for the plaquettes of the six planes.
    Pd        for each plane p: A qA(p) ≤ u qB(p) + d(p) B, qA, qB the insertions of the plaquette (0, p) in the half and in the full box; d(p) may have any sign
    md_pd     **so the means of the action satisfy BetaTan.Md with D = (number of sites) Σ_p d(p)**
    PlaqB s K **the condition (OPEN)**: on the barrier of ym/BandDer such d exist with (number of sites) Σ_p d(p) ≤ 1.017 (s + 1) (1 + β)^s
    mean, band  **PlaqB gives BandDer.MeanB and so BandZero.Band0**
  In ym/PlaqMean one number d served all planes.  Here only the sum counts, so a loss in the planes with the time direction may be paid by a gain in the space planes.
  By hand, for the transfer matrix the two sums are the electric and the magnetic energy of the excited states over the ground state, their sum is the excitation
  energy, and the condition asks that the difference of the two is at most a constant times the excitation energy plus the inverse of the time.  This is not proved; Band0, OneCell and
  T45 stay open.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.BandDer
import ym.PlaqMean

namespace BandPlaq

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP HaarGenI SphPos IntPos LinkOut SliceKer LatKer Recode LimLe GSeq GBox BoxDbl SideLim FluxSwap ClosedStep ClosedCyc ClosedOne
open TwistGap UnitAct
open TwistBox (St YL inc inc_lt rg rg_lt fm mem_fm pls sg pls_lt)
open ExpRat (cfQ)
open SU2Char (cN)
open YMChain (Pos)
open LossFall (Ls fq fq_big)
open LossSplit (hq hq_big)
open BetaTan (mn mP Mh Mf Md MeanGap)
open BandDer (bar slo MeanB)
open BandZero (Band0)
open PlaqMean

/-- the comparison of the plaquettes plane by plane -/
def Pd (k : Nat) (g g' u : Q) (d : Nat × Nat → Q) : Prop := ∀ p, p ∈ pls →
  Le (fun m => ratR.mul (PF (hq k) F0 (b2 g) m) (Qh k g p m)) (fun m => ratR.add (ratR.mul u (Qf k g' p m)) (ratR.mul (d p) (PF (fq k) F0 (b2 g) m)))

/-- the number of sites times the sum over the planes -/
def tot (k : Nat) (d : Nat × Nat → Q) : Q := ratR.mul (cN ratR (stG (fq k)).length) (ss d pls)

theorem ss_mr {A : Type} (t : Q) (f : A → Q) : ∀ L : List A, ss (fun a => ratR.mul (f a) t) L = ratR.mul (ss f L) t
  | [] => by
    show ratR.zero = ratR.mul ratR.zero t
    lib_ring
  | a :: L => by
    show ratR.add (ratR.mul (f a) t) (ss (fun a => ratR.mul (f a) t) L) = ratR.mul (ratR.add (f a) (ss f L)) t
    rw [ss_mr t f L]
    lib_ring

/-- **the means of the action from the sum over the planes** -/
theorem md_pd (k : Nat) (g g' u : Q) (d : Nat × Nat → Q) (h : Pd k g g' u d) : Md k g g' u (tot k d) := by
  have a := cm_le (cN ratR (stG (fq k)).length) (B2Box.cN_nn ratR ratO one_nn _) _ _ (le_ss _ _ pls h)
  refine le_cg _ _ _ _ (fun m => ?_) (fun m => ?_) a
  · show ratR.mul (cN ratR (stG (fq k)).length) (ss (fun p => ratR.mul (PF (hq k) F0 (b2 g) m) (Qh k g p m)) pls) =
      ratR.mul (ratR.add (PF (hq k) F0 (b2 g) m) (PF (hq k) F0 (b2 g) m)) (mn (hq k) (sg F0) (b2 g) m)
    rw [PlaqMean.ss_mul, mn_vol _ _ (fl0 _), len_fq, SU2Char.cN_add]
    show ratR.mul _ (ratR.mul _ (q6 (hq k) (sg F0) (b2 g) m)) = _
    generalize q6 (hq k) (sg F0) (b2 g) m = q
    generalize PF (hq k) F0 (b2 g) m = z
    generalize cN ratR (stG (hq k)).length = v
    lib_ring
  · show ratR.mul (cN ratR (stG (fq k)).length) (ss (fun p => ratR.add (ratR.mul u (Qf k g' p m)) (ratR.mul (d p) (PF (fq k) F0 (b2 g) m))) pls) =
      ratR.add (ratR.mul u (mn (fq k) (sg F0) (b2 g') m)) (ratR.mul (tot k d) (PF (fq k) F0 (b2 g) m))
    rw [ss_add, PlaqMean.ss_mul, ss_mr, mn_vol _ _ (fl0 _)]
    show ratR.mul _ (ratR.add (ratR.mul u (q6 (fq k) (sg F0) (b2 g') m)) _) = ratR.add _ (ratR.mul (ratR.mul (cN ratR (stG (fq k)).length) (ss d pls)) _)
    generalize q6 (fq k) (sg F0) (b2 g') m = q
    generalize PF (fq k) F0 (b2 g) m = z
    generalize cN ratR (stG (fq k)).length = v
    generalize ss d pls = n
    lib_ring

/-- **the plaquettes on the barrier (open)** -/
def PlaqB (s K : Nat) : Prop := ∀ G : Q, ratO.le ratR.zero G → ∀ k, K ≤ k → ∃ a, Pos ratR ratO a ∧
  ∀ g g' : Q, ratO.le ratR.zero g → ratO.le ratR.zero g' → ratO.le (b2 g') G → ratO.le (b2 g') (b2 g) → ratO.le (b2 g) (ratR.add (b2 g') a) →
    Ls g' k (bar s g') → ∃ d, ratO.le (tot k d) (slo s g') ∧ Pd k g g' (bar s g') d

theorem mean (s K : Nat) (H : PlaqB s K) : MeanB s K := fun G hG k hk => by
  obtain ⟨a, ha, S⟩ := H G hG k hk
  refine ⟨a, ha, fun g g' hg hg' hl h1 h2 f => ?_⟩
  obtain ⟨d, hd, h⟩ := S g g' hg hg' hl h1 h2 f
  refine le_tran _ _ _ (md_pd k g g' _ d h) (le_of _ _ (fun m => ratO.add_le_add _ _ _ _ (ratO.le_refl _) ?_))
  have q := ratO.mul_nonneg _ _ (UVRec.to_sub ratR ratO _ _ hd) ((pf_nb _ (fq_big k) F0 (b2 g) (b2_nn g hg)).nn m)
  refine UVRec.of_cert ratR ratO _ _ _ q ?_
  generalize PF (fq k) F0 (b2 g) m = z
  generalize tot k d = x
  generalize slo s g' = y
  lib_ring

/-- **Band0 from the plaquettes** -/
theorem band (s K : Nat) (H : PlaqB s K) : Band0 (l 10170) (s + 1) K := BandDer.band s K (mean s K H)

end BandPlaq
#print axioms BandPlaq.ss_mr
#print axioms BandPlaq.md_pd
#print axioms BandPlaq.mean
#print axioms BandPlaq.band
