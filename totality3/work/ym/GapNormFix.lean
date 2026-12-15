/-
  ym/GapNormFix — T45C-g5 step 7: the transfer-matrix gap of the normalised connected plaquette correlations at a
  fixed truncation order N, for every gauge group G with a Haar integral, at strong coupling, with constants that do
  not depend on the box.  With z = Z_N(1) > 0, s = 1/z³ and the centred correlation Γ_a(t) of ym/CSCenD (so
  s Γ_a(t) = ⟨w_a w_t⟩ − ⟨w_a⟩⟨w_t⟩ for the normalised expectations ⟨F⟩ = Z_N(F)/Z_N(1), ym/NormCen):
  if the clustering bound of ym/PlaqClus holds at order N for the pair (a, tm(k+1)) and the error is small,
  ¬ (e^{2^{k+1}} ≤ δ′ (W_{k+1} + B^{2^{k+1}−1})) with δ′ = dE(sE, M), then
      s Γ_a(b − 1) + 2sE ≤ r (s Γ_a(b) + 2sE) + e.
  Unlike ym/GapFix, the clustering enters through NormCen.clus_norm (2 sΓ ≤ B* + ε) and the length condition is
  r B_c ≤ 2^{k+1} e with no bound Z_m of the partition function: every constant is box-free.
    gap_norm_fixed  the statement above
  Lean 4 core only, no axioms.
-/
import ym.GapNormCen
import ym.GapFix
import ym.NormCen

namespace GapNormFix

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP CSPlaq
  CSGap LinkIntegral Indep CSCenD

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
/-- **the gap of the normalised connected plaquette correlation at a fixed order** -/
theorem gap_norm_fixed (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (hN : 0 < G.N) (hB : 0 < 2 * G.N * G.N)
    (K : Nat) (β : Q) (hβ : ratPos.nn β) (N : Nat) (c1 c2 c3 d1 d2 d3 : Nat) (ν : Dir) (hν : ν ≠ Dir.d0)
    (h1 : c1 < 2 * (K + 1)) (h2 : c2 < 2 * (K + 1)) (h3 : c3 < 2 * (K + 1)) (k1 : d1 < 2 * (K + 1))
    (k2 : d2 < 2 * (K + 1)) (k3 : d3 < 2 * (K + 1))
    (a b : Nat) (eab : a + b + 1 = 2 * K + 2) (tm : Nat → Nat) (h0 : tm 0 + 1 = b)
    (k : Nat) (htm : ∀ j, j < k + 1 → tm (j + 1) + (ee j + 1) = tm j)
    (μ : Q) (hz : ratO.le ratR.zero (ZNG G h (K + 1) β (mpC oneQ) N)) (hz0 : ZNG G h (K + 1) β (mpC oneQ) N ≠ ratR.zero)
    (hm1 : ratO.le (ratR.neg μ) (ZNG G h (K + 1) β (wT G.N (K + 1) a c1 c2 c3 ν.idx d1 d2 d3) N))
    (hm2 : ratO.le (ZNG G h (K + 1) β (wT G.N (K + 1) a c1 c2 c3 ν.idx d1 d2 d3) N) μ)
    (κs y u ε : Q) (hκ : ratO.le ratR.one κs) (hy : ratO.le ratR.zero y) (hu : ratO.le ratR.zero u) (hε : ratO.le ratR.zero ε)
    (E M B r e : Q) (hE : ratPos.nn E) (hE0 : E ≠ ratR.zero)
    (hTE : ratO.le (Ecen K β N (ZNG G h (K + 1) β (mpC oneQ) N) μ) E)
    (hM1 : ratO.le ratR.one M)
    (hM : ∀ j, j < k + 1 → ratO.le (ratR.mul (NormCen.i3 (ZNG G h (K + 1) β (mpC oneQ) N))
      (Gc G h K β N c1 c2 c3 ν.idx d1 d2 d3 a (tm j))) M)
    (hj : ∀ j, j < k + 1 → a + (ee j + 1) < K + 1)
    (hC0B : ratO.le (ratR.add (ratR.mul (NormCen.i3 (ZNG G h (K + 1) β (mpC oneQ) N)) (Gc G h K β N c1 c2 c3 ν.idx d1 d2 d3 a b))
      (ratR.add (ratR.mul (NormCen.i3 (ZNG G h (K + 1) β (mpC oneQ) N)) E)
        (ratR.mul (NormCen.i3 (ZNG G h (K + 1) β (mpC oneQ) N)) E))) B)
    (haB : ∀ j, j ≤ k + 1 → ratO.le (ratR.add (ratR.mul (NormCen.i3 (ZNG G h (K + 1) β (mpC oneQ) N))
        (Gc G h K β N c1 c2 c3 ν.idx d1 d2 d3 a (tm j)))
      (ratR.add (ratR.mul (NormCen.i3 (ZNG G h (K + 1) β (mpC oneQ) N)) E)
        (ratR.mul (NormCen.i3 (ZNG G h (K + 1) β (mpC oneQ) N)) E))) B)
    (hδ1 : ratO.le (CSGapN.dE (ratR.mul (NormCen.i3 (ZNG G h (K + 1) β (mpC oneQ) N)) E) M) ratR.one)
    (hr : ratO.le ratR.zero r) (hur : ratO.le u (ratR.mul r r)) (he : ratO.le ratR.zero e)
    (hεE : ratO.le ε (ratR.mul (NormCen.i3 (ZNG G h (K + 1) β (mpC oneQ) N)) E))
    (hclN : TMZ.AbsLe ratR ratO
      (ratR.mul (ratR.add (PlaqClus.Bstar κs y u (ee k + 1)) ε)
        (ratR.mul (ZNG G h (K + 1) β (mpC oneQ) N) (ZNG G h (K + 1) β (mpC oneQ) N)))
      (ratR.add
        (ratR.add (ratR.mul (ZNG G h (K + 1) β (mpMul (wT G.N (K + 1) a c1 c2 c3 ν.idx d1 d2 d3)
            (wT G.N (K + 1) (tm (k + 1)) c1 c2 c3 ν.idx d1 d2 d3)) N) (ZNG G h (K + 1) β (mpC oneQ) N))
          (ratR.neg (ratR.mul (ZNG G h (K + 1) β (wT G.N (K + 1) a c1 c2 c3 ν.idx d1 d2 d3) N)
            (ZNG G h (K + 1) β (wT G.N (K + 1) (tm (k + 1)) c1 c2 c3 ν.idx d1 d2 d3) N))))
        (ratR.add (ratR.mul (ZNG G h (K + 1) β (mpMul (wT G.N (K + 1) a c1 c2 c3 ν.idx d1 d2 d3)
            (wT G.N (K + 1) (tm (k + 1)) c1 c2 c3 ν.idx d1 d2 d3)) N) (ZNG G h (K + 1) β (mpC oneQ) N))
          (ratR.neg (ratR.mul (ZNG G h (K + 1) β (wT G.N (K + 1) a c1 c2 c3 ν.idx d1 d2 d3) N)
            (ZNG G h (K + 1) β (wT G.N (K + 1) (tm (k + 1)) c1 c2 c3 ν.idx d1 d2 d3) N))))))
    (hL : ratO.le (ratR.mul r (GapFix.Bc κs y)) (ratR.mul (natR ratR (ee k + ee k + 2)) e))
    (hsmall : ¬ ratO.le (pwR ratR e (ee k + ee k + 2))
      (ratR.mul (CSGapN.dE (ratR.mul (NormCen.i3 (ZNG G h (K + 1) β (mpC oneQ) N)) E) M)
        (ratR.add (CSErr.wErr ratR B (k + 1)) (pwR ratR B (ee (k + 1)))))) :
    ratO.le (ratR.add (ratR.mul (NormCen.i3 (ZNG G h (K + 1) β (mpC oneQ) N)) (Gc G h K β N c1 c2 c3 ν.idx d1 d2 d3 a (tm 0)))
        (ratR.add (ratR.mul (NormCen.i3 (ZNG G h (K + 1) β (mpC oneQ) N)) E)
          (ratR.mul (NormCen.i3 (ZNG G h (K + 1) β (mpC oneQ) N)) E)))
      (ratR.add (ratR.mul r (ratR.add (ratR.mul (NormCen.i3 (ZNG G h (K + 1) β (mpC oneQ) N))
          (Gc G h K β N c1 c2 c3 ν.idx d1 d2 d3 a b))
        (ratR.add (ratR.mul (NormCen.i3 (ZNG G h (K + 1) β (mpC oneQ) N)) E)
          (ratR.mul (NormCen.i3 (ZNG G h (K + 1) β (mpC oneQ) N)) E)))) e) := by
  obtain ⟨hν0, hν4⟩ := GapFix.idx_ne0 ν hν
  have hM0 : ratO.le ratR.zero M := ratO.le_trans _ _ _ one_nn hM1
  have hEq : ratO.le ratR.zero E := nn_of_eq (by unfold sub; lib_ring) hE
  have hs := NormCen.i3_nn _ hz hz0
  have hκ0 : ratO.le ratR.zero κs := ratO.le_trans _ _ _ one_nn hκ
  have hBc : ratO.le ratR.zero (GapFix.Bc κs y) := by
    have h2 : ratO.le ratR.zero (ratR.add ratR.one ratR.one) := TMZ.nn_add ratR ratO _ _ one_nn one_nn
    exact ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ h2 h2)
        (GapWilsonLim.pw_nnG ratR ratO one_nn _ (ratO.mul_nonneg _ _ hκ0 hκ0) _))
      (GapWilsonLim.pw_nnG ratR ratO one_nn _ (TMZ.nn_add ratR ratO _ _ one_nn hy) _)
  -- the normalised clustering: 2 sΓ ≤ B_c u^R + ε
  have hc0 := NormCen.clus_norm _ _ _ _ _ hz hz0 hclN
  rw [GapFix.bstar_eq] at hc0
  have hg : ratO.le (ratR.add (ratR.mul (NormCen.i3 (ZNG G h (K + 1) β (mpC oneQ) N))
        (Gc G h K β N c1 c2 c3 ν.idx d1 d2 d3 a (tm (k + 1))))
      (ratR.mul (NormCen.i3 (ZNG G h (K + 1) β (mpC oneQ) N)) (Gc G h K β N c1 c2 c3 ν.idx d1 d2 d3 a (tm (k + 1)))))
      (ratR.mul ratR.one (ratR.mul (ratR.add (ratR.mul (GapFix.Bc κs y) (pwR ratR u (ee k + 1))) ε)
        (ratR.mul ratR.one ratR.one))) := by
    have t := TMZ.nn_sub_of_le ratR ratO _ _ hc0
    refine RatioGap.le_of_sub ratR ratO _ _ (TMZ.nn_eq ratR ratO _ _ ?_ t)
    unfold Gc
    lib_ring
  have hεE' : ratO.le (ratR.mul (ratR.mul (ratR.mul ratR.one ratR.one) ratR.one) ε)
      (ratR.mul (NormCen.i3 (ZNG G h (K + 1) β (mpC oneQ) N)) E) := by
    have e1 : ratR.mul (ratR.mul (ratR.mul ratR.one ratR.one) ratR.one) ε = ε := by lib_ring
    rw [e1]; exact hεE
  have hcl := CSHcl.hcl_alg _ (ratR.mul (NormCen.i3 (ZNG G h (K + 1) β (mpC oneQ) N)) E) M ratR.one ratR.one
    (GapFix.Bc κs y) u r ε k one_nn (ratO.le_refl _) hBc hu hur hε (ratO.mul_nonneg _ _ hs hEq) hM1 hεE' hg
  have hL' : ratO.le (ratR.mul r (ratR.mul (ratR.mul (ratR.mul ratR.one ratR.one) ratR.one) (GapFix.Bc κs y)))
      (ratR.mul (natR ratR (ee k + ee k + 2)) e) := by
    have e1 : ratR.mul (ratR.mul (ratR.mul ratR.one ratR.one) ratR.one) (GapFix.Bc κs y) = GapFix.Bc κs y := by lib_ring
    rw [e1]; exact hL
  have ez : ZNG G h (K + 1) β (mpC oneQ) N = ZNG G h (K + 1) β (mpC oneQ) N ∨
      ZNG G h (K + 1) β (mpC oneQ) N = ratR.neg (ZNG G h (K + 1) β (mpC oneQ) N) := Or.inl rfl
  cases ratO.le_total
      (ratR.add (ratR.mul (NormCen.i3 (ZNG G h (K + 1) β (mpC oneQ) N)) (Gc G h K β N c1 c2 c3 ν.idx d1 d2 d3 a (tm 0)))
        (ratR.add (ratR.mul (NormCen.i3 (ZNG G h (K + 1) β (mpC oneQ) N)) E)
          (ratR.mul (NormCen.i3 (ZNG G h (K + 1) β (mpC oneQ) N)) E)))
      (ratR.add (ratR.mul r (ratR.add (ratR.mul (NormCen.i3 (ZNG G h (K + 1) β (mpC oneQ) N))
          (Gc G h K β N c1 c2 c3 ν.idx d1 d2 d3 a b))
        (ratR.add (ratR.mul (NormCen.i3 (ZNG G h (K + 1) β (mpC oneQ) N)) E)
          (ratR.mul (NormCen.i3 (ZNG G h (K + 1) β (mpC oneQ) N)) E)))) e) with
  | inl hle => exact hle
  | inr hc =>
    exact absurd (GapNormCen.gap_cen_s G h hh hgrp hOX hN hB K β hβ N c1 c2 c3 ν.idx d1 d2 d3 h1 h2 h3 k1 k2 k3 hν0 hν4
      a b eab tm h0 k htm _ μ hz ez hm1 hm2 _ hs E M B r
      (ratR.mul (ratR.mul (ratR.mul ratR.one ratR.one) ratR.one) (GapFix.Bc κs y)) e
      hE hE0 hTE hM0 hM hj hC0B haB hδ1 hr he hcl hL' hc) hsmall

end

end GapNormFix

#print axioms GapNormFix.gap_norm_fixed
