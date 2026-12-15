/-
  ym/ObsNormFix — T45C-g5 step g5-8: ym/GapNormFix.gap_norm_fixed for an abstract time-indexed observable O (the
  hypotheses of ym/ObsCenD) with an abstract clustering constant B_c u^R: with z = Z_N(1) > 0, s = 1/z³, if the
  clustering bound holds at order N for (a, tm(k+1)) and the error is small, then
      s Γ_a(b − 1) + 2sE ≤ r (s Γ_a(b) + 2sE) + e,
  with box-free constants (no bound of the partition function).
    gap_norm_fixedO   the statement
  Lean 4 core only, no axioms.
-/
import ym.ObsNormCen
import ym.NormCen
import ym.CSHcl

namespace ObsNormFix

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP CSPlaq
  CSGap LinkIntegral Indep CSCenD ThetaDep LatVars

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
/-- **the gap of the normalised connected correlation of an abstract observable at a fixed order** -/
theorem gap_norm_fixedO (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (hN : 0 < G.N) (hB : 0 < 2 * G.N * G.N)
    (K : Nat) (β : Q) (hβ : ratPos.nn β) (N : Nat) (O : Nat → MP) (w : Nat)
    (hV : ∀ t, t + w < K + 1 → VarsIn (PL G.N (K + 1)) (O t))
    (hθ : ∀ a b, a + w < K + 1 → a + b + 1 = 2 * K + 2 → PEq (subst (LatLim.sθL G.N (K + 1)) (O a)) (O b))
    (hBd : ∀ t, t < 2 * (K + 1) → BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks (K + 1))) ratR.one (O t))
    (hsym : ∀ a1 a2 b1 b2 k, a1 + k = a2 → a2 + w < K + 1 → a1 + b1 + 1 = 2 * K + 2 → a2 + b2 + 1 = 2 * K + 2 →
      ZNG G h (K + 1) β (mpMul (O a1) (O b2)) N = ZNG G h (K + 1) β (mpMul (O a2) (O b1)) N)
    (hsh : ∀ s k j i, s + k + w < K + 1 → j + k + w < K + 1 → i + (j + k) + 1 = 2 * K + 2 →
      ZNG G h (K + 1) β (mpMul (O s) (O i)) N = ZNG G h (K + 1) β (mpMul (O (s + k)) (O (i + k))) N)
    (hZ : ∀ t, t + w < K + 1 → ZNG G h (K + 1) β (O t) N = ZNG G h (K + 1) β (O 0) N)
    (a b : Nat) (eab : a + b + 1 = 2 * K + 2) (tm : Nat → Nat) (st : Nat) (h0 : tm 0 + st = b)
    (k : Nat) (htm : ∀ j, j < k + 1 → tm (j + 1) + st * (ee j + 1) = tm j)
    (μ : Q) (hz : ratO.le ratR.zero (ZNG G h (K + 1) β (mpC oneQ) N)) (hz0 : ZNG G h (K + 1) β (mpC oneQ) N ≠ ratR.zero)
    (hm1 : ratO.le (ratR.neg μ) (ZNG G h (K + 1) β (O a) N))
    (hm2 : ratO.le (ZNG G h (K + 1) β (O a) N) μ)
    (Bc u ε : Q) (hBc : ratO.le ratR.zero Bc) (hu : ratO.le ratR.zero u) (hε : ratO.le ratR.zero ε)
    (E M B r e : Q) (hE : ratPos.nn E) (hE0 : E ≠ ratR.zero)
    (hTE : ratO.le (CSCenD.Ecen K β N (ZNG G h (K + 1) β (mpC oneQ) N) μ) E)
    (hM1 : ratO.le ratR.one M)
    (hM : ∀ j, j < k + 1 → ratO.le (ratR.mul (NormCen.i3 (ZNG G h (K + 1) β (mpC oneQ) N))
      (ObsCenD.GcO G h K β N O a (tm j))) M)
    (hj : ∀ j, j < k + 1 → a + st * (ee j + 1) + st * (ee j + 1) + w < K + 1)
    (hC0B : ratO.le (ratR.add (ratR.mul (NormCen.i3 (ZNG G h (K + 1) β (mpC oneQ) N)) (ObsCenD.GcO G h K β N O a b))
      (ratR.add (ratR.mul (NormCen.i3 (ZNG G h (K + 1) β (mpC oneQ) N)) E)
        (ratR.mul (NormCen.i3 (ZNG G h (K + 1) β (mpC oneQ) N)) E))) B)
    (haB : ∀ j, j ≤ k + 1 → ratO.le (ratR.add (ratR.mul (NormCen.i3 (ZNG G h (K + 1) β (mpC oneQ) N))
        (ObsCenD.GcO G h K β N O a (tm j)))
      (ratR.add (ratR.mul (NormCen.i3 (ZNG G h (K + 1) β (mpC oneQ) N)) E)
        (ratR.mul (NormCen.i3 (ZNG G h (K + 1) β (mpC oneQ) N)) E))) B)
    (hδ1 : ratO.le (CSGapN.dE (ratR.mul (NormCen.i3 (ZNG G h (K + 1) β (mpC oneQ) N)) E) M) ratR.one)
    (hr : ratO.le ratR.zero r) (hur : ratO.le u (ratR.mul r r)) (he : ratO.le ratR.zero e)
    (hεE : ratO.le ε (ratR.mul (NormCen.i3 (ZNG G h (K + 1) β (mpC oneQ) N)) E))
    (hclN : TMZ.AbsLe ratR ratO
      (ratR.mul (ratR.add (ratR.mul Bc (pwR ratR u (ee k + 1))) ε)
        (ratR.mul (ZNG G h (K + 1) β (mpC oneQ) N) (ZNG G h (K + 1) β (mpC oneQ) N)))
      (ratR.add
        (ratR.add (ratR.mul (ZNG G h (K + 1) β (mpMul (O a)
            (O (tm (k + 1)))) N) (ZNG G h (K + 1) β (mpC oneQ) N))
          (ratR.neg (ratR.mul (ZNG G h (K + 1) β (O a) N)
            (ZNG G h (K + 1) β (O (tm (k + 1))) N))))
        (ratR.add (ratR.mul (ZNG G h (K + 1) β (mpMul (O a)
            (O (tm (k + 1)))) N) (ZNG G h (K + 1) β (mpC oneQ) N))
          (ratR.neg (ratR.mul (ZNG G h (K + 1) β (O a) N)
            (ZNG G h (K + 1) β (O (tm (k + 1))) N))))))
    (hL : ratO.le (ratR.mul r Bc) (ratR.mul (natR ratR (ee k + ee k + 2)) e))
    (hsmall : ¬ ratO.le (pwR ratR e (ee k + ee k + 2))
      (ratR.mul (CSGapN.dE (ratR.mul (NormCen.i3 (ZNG G h (K + 1) β (mpC oneQ) N)) E) M)
        (ratR.add (CSErr.wErr ratR B (k + 1)) (pwR ratR B (ee (k + 1)))))) :
    ratO.le (ratR.add (ratR.mul (NormCen.i3 (ZNG G h (K + 1) β (mpC oneQ) N)) (ObsCenD.GcO G h K β N O a (tm 0)))
        (ratR.add (ratR.mul (NormCen.i3 (ZNG G h (K + 1) β (mpC oneQ) N)) E)
          (ratR.mul (NormCen.i3 (ZNG G h (K + 1) β (mpC oneQ) N)) E)))
      (ratR.add (ratR.mul r (ratR.add (ratR.mul (NormCen.i3 (ZNG G h (K + 1) β (mpC oneQ) N))
          (ObsCenD.GcO G h K β N O a b))
        (ratR.add (ratR.mul (NormCen.i3 (ZNG G h (K + 1) β (mpC oneQ) N)) E)
          (ratR.mul (NormCen.i3 (ZNG G h (K + 1) β (mpC oneQ) N)) E)))) e) := by
  have hM0 : ratO.le ratR.zero M := ratO.le_trans _ _ _ one_nn hM1
  have hEq : ratO.le ratR.zero E := nn_of_eq (by unfold sub; lib_ring) hE
  have hs := NormCen.i3_nn _ hz hz0
  -- the normalised clustering: 2 sΓ ≤ B_c u^R + ε
  have hc0 := NormCen.clus_norm _ _ _ _ _ hz hz0 hclN
  have hg : ratO.le (ratR.add (ratR.mul (NormCen.i3 (ZNG G h (K + 1) β (mpC oneQ) N))
        (ObsCenD.GcO G h K β N O a (tm (k + 1))))
      (ratR.mul (NormCen.i3 (ZNG G h (K + 1) β (mpC oneQ) N)) (ObsCenD.GcO G h K β N O a (tm (k + 1)))))
      (ratR.mul ratR.one (ratR.mul (ratR.add (ratR.mul Bc (pwR ratR u (ee k + 1))) ε)
        (ratR.mul ratR.one ratR.one))) := by
    have t := TMZ.nn_sub_of_le ratR ratO _ _ hc0
    refine RatioGap.le_of_sub ratR ratO _ _ (TMZ.nn_eq ratR ratO _ _ ?_ t)
    unfold ObsCenD.GcO
    lib_ring
  have hεE' : ratO.le (ratR.mul (ratR.mul (ratR.mul ratR.one ratR.one) ratR.one) ε)
      (ratR.mul (NormCen.i3 (ZNG G h (K + 1) β (mpC oneQ) N)) E) := by
    have e1 : ratR.mul (ratR.mul (ratR.mul ratR.one ratR.one) ratR.one) ε = ε := by lib_ring
    rw [e1]; exact hεE
  have hcl := CSHcl.hcl_alg _ (ratR.mul (NormCen.i3 (ZNG G h (K + 1) β (mpC oneQ) N)) E) M ratR.one ratR.one
    Bc u r ε k one_nn (ratO.le_refl _) hBc hu hur hε (ratO.mul_nonneg _ _ hs hEq) hM1 hεE' hg
  have hL' : ratO.le (ratR.mul r (ratR.mul (ratR.mul (ratR.mul ratR.one ratR.one) ratR.one) Bc))
      (ratR.mul (natR ratR (ee k + ee k + 2)) e) := by
    have e1 : ratR.mul (ratR.mul (ratR.mul ratR.one ratR.one) ratR.one) Bc = Bc := by lib_ring
    rw [e1]; exact hL
  have ez : ZNG G h (K + 1) β (mpC oneQ) N = ZNG G h (K + 1) β (mpC oneQ) N ∨
      ZNG G h (K + 1) β (mpC oneQ) N = ratR.neg (ZNG G h (K + 1) β (mpC oneQ) N) := Or.inl rfl
  cases ratO.le_total
      (ratR.add (ratR.mul (NormCen.i3 (ZNG G h (K + 1) β (mpC oneQ) N)) (ObsCenD.GcO G h K β N O a (tm 0)))
        (ratR.add (ratR.mul (NormCen.i3 (ZNG G h (K + 1) β (mpC oneQ) N)) E)
          (ratR.mul (NormCen.i3 (ZNG G h (K + 1) β (mpC oneQ) N)) E)))
      (ratR.add (ratR.mul r (ratR.add (ratR.mul (NormCen.i3 (ZNG G h (K + 1) β (mpC oneQ) N))
          (ObsCenD.GcO G h K β N O a b))
        (ratR.add (ratR.mul (NormCen.i3 (ZNG G h (K + 1) β (mpC oneQ) N)) E)
          (ratR.mul (NormCen.i3 (ZNG G h (K + 1) β (mpC oneQ) N)) E)))) e) with
  | inl hle => exact hle
  | inr hc =>
    exact absurd (ObsNormCen.gap_cen_sO G h hh hgrp hOX hN hB K β hβ N O w hV hθ hBd hsym hsh hZ
      a b eab tm st h0 k htm _ μ hz ez hm1 hm2 _ hs E M B r
      (ratR.mul (ratR.mul (ratR.mul ratR.one ratR.one) ratR.one) Bc) e
      hE hE0 hTE hM0 hM hj hC0B haB hδ1 hr he hcl hL' hc) hsmall

end

end ObsNormFix

#print axioms ObsNormFix.gap_norm_fixedO
