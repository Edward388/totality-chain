/-
  ym/GapFix — T45C-g5 step 6d(iii): the transfer-matrix gap of the centred plaquette correlations at a fixed
  truncation order N on a fixed periodic box, for every gauge group G with a Haar integral, at strong coupling.
  With the centred correlation Γ_a(t) of ym/CSCenD, the mirror b of a and the chain times tm j = b − 2ʲ:
  if the clustering bound of ym/PlaqClus holds at order N for the pair (a, tm(k+1)), with the uniform constant
  B* = B_c u^{2ᵏ}, and the error is small,  ¬ (e^{2^{k+1}} ≤ δ (W_{k+1} + B^{2^{k+1}−1})),  then
      Γ_a(b − 1) + 2E ≤ r (Γ_a(b) + 2E) + e,
  i.e. the centred correlation at time separation 2a + 2 is at most r times the one at 2a + 1, up to e.
  The proof feeds the clustering bound through PlaqClus.gam_bound and CSHcl.hcl_alg into the hypothesis `hcl` of
  CSCenD.gap_cen and uses the decidable order of Q for the contrapositive.
    Bc         the constant 4 (κ²)^{192} (1 + y)^{192}, so that B* = B_c u^R
    bstar_eq   Bstar κ y u R = B_c u^R
    idx_ne0    ν.idx ≠ 0 for ν ≠ d0, and ν.idx < 4
    gap_fixed  the statement above
  Lean 4 core only, no axioms.
-/
import ym.CSCenD
import ym.PlaqClus
import ym.CSHcl

namespace GapFix

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP CSPlaq LinkIntegral Indep
  CSGap LinkIntegral Indep CSCenD

/-- the u-free part of the clustering constant -/
def Bc (κs y : Q) : Q :=
  ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one))
    (pwR ratR (ratR.mul κs κs) (8 * 24))) (pwR ratR (ratR.add ratR.one y) (8 * 24))

theorem bstar_eq (κs y u : Q) (R : Nat) : PlaqClus.Bstar κs y u R = ratR.mul (Bc κs y) (pwR ratR u R) := by
  unfold PlaqClus.Bstar Bc
  generalize pwR ratR (ratR.mul κs κs) (8 * 24) = A
  generalize pwR ratR (ratR.add ratR.one y) (8 * 24) = Y
  generalize pwR ratR u R = U
  lib_ring

theorem idx_ne0 (ν : Dir) (hν : ν ≠ Dir.d0) : ν.idx ≠ 0 ∧ ν.idx < 4 := by
  cases ν with
  | d0 => exact absurd rfl hν
  | d1 => exact ⟨by decide, by decide⟩
  | d2 => exact ⟨by decide, by decide⟩
  | d3 => exact ⟨by decide, by decide⟩

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
/-- **the gap of the centred plaquette correlation at a fixed order** -/
theorem gap_fixed (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (hN : 0 < G.N) (hB : 0 < 2 * G.N * G.N)
    (K : Nat) (β : Q) (hβ : ratPos.nn β) (N : Nat) (c1 c2 c3 d1 d2 d3 : Nat) (ν : Dir) (hν : ν ≠ Dir.d0)
    (h1 : c1 < 2 * (K + 1)) (h2 : c2 < 2 * (K + 1)) (h3 : c3 < 2 * (K + 1)) (k1 : d1 < 2 * (K + 1))
    (k2 : d2 < 2 * (K + 1)) (k3 : d3 < 2 * (K + 1))
    (a b : Nat) (eab : a + b + 1 = 2 * K + 2) (tm : Nat → Nat) (h0 : tm 0 + 1 = b)
    (k : Nat) (htm : ∀ j, j < k + 1 → tm (j + 1) + (ee j + 1) = tm j)
    (pz μ Zm : Q) (hpz : ratO.le ratR.zero pz) (hZm : ratO.le pz Zm)
    (ez : ZNG G h (K + 1) β (mpC oneQ) N = pz ∨ ZNG G h (K + 1) β (mpC oneQ) N = ratR.neg pz)
    (hm1 : ratO.le (ratR.neg μ) (ZNG G h (K + 1) β (wT G.N (K + 1) a c1 c2 c3 ν.idx d1 d2 d3) N))
    (hm2 : ratO.le (ZNG G h (K + 1) β (wT G.N (K + 1) a c1 c2 c3 ν.idx d1 d2 d3) N) μ)
    (κs y u ε : Q) (hκ : ratO.le ratR.one κs) (hy : ratO.le ratR.zero y) (hu : ratO.le ratR.zero u) (hε : ratO.le ratR.zero ε)
    (E M B r e : Q) (hE : ratPos.nn E) (hE0 : E ≠ ratR.zero) (hTE : ratO.le (Ecen K β N pz μ) E)
    (hM1 : ratO.le ratR.one M)
    (hM : ∀ j, j < k + 1 → ratO.le (Gc G h K β N c1 c2 c3 ν.idx d1 d2 d3 a (tm j)) M)
    (hj : ∀ j, j < k + 1 → a + (ee j + 1) < K + 1)
    (hC0B : ratO.le (ratR.add (Gc G h K β N c1 c2 c3 ν.idx d1 d2 d3 a b) (ratR.add E E)) B)
    (haB : ∀ j, j ≤ k + 1 → ratO.le (ratR.add (Gc G h K β N c1 c2 c3 ν.idx d1 d2 d3 a (tm j)) (ratR.add E E)) B)
    (hδ1 : ratO.le (CSGapN.dE E M) ratR.one) (hr : ratO.le ratR.zero r) (hur : ratO.le u (ratR.mul r r))
    (he : ratO.le ratR.zero e)
    (hεE : ratO.le (ratR.mul (ratR.mul (ratR.mul Zm Zm) Zm) ε) E)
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
    (hL : ratO.le (ratR.mul r (ratR.mul (ratR.mul (ratR.mul Zm Zm) Zm) (Bc κs y)))
      (ratR.mul (natR ratR (ee k + ee k + 2)) e))
    (hsmall : ¬ ratO.le (pwR ratR e (ee k + ee k + 2))
      (ratR.mul (CSGapN.dE E M) (ratR.add (CSErr.wErr ratR B (k + 1)) (pwR ratR B (ee (k + 1)))))) :
    ratO.le (ratR.add (Gc G h K β N c1 c2 c3 ν.idx d1 d2 d3 a (tm 0)) (ratR.add E E))
      (ratR.add (ratR.mul r (ratR.add (Gc G h K β N c1 c2 c3 ν.idx d1 d2 d3 a b) (ratR.add E E))) e) := by
  obtain ⟨hν0, hν4⟩ := idx_ne0 ν hν
  have hM0 : ratO.le ratR.zero M := ratO.le_trans _ _ _ one_nn hM1
  have hEq : ratO.le ratR.zero E := nn_of_eq (by unfold sub; lib_ring) hE
  have hκ0 : ratO.le ratR.zero κs := ratO.le_trans _ _ _ one_nn hκ
  have hBc : ratO.le ratR.zero (Bc κs y) := by
    have h2 : ratO.le ratR.zero (ratR.add ratR.one ratR.one) := TMZ.nn_add ratR ratO _ _ one_nn one_nn
    exact ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ h2 h2)
        (GapWilsonLim.pw_nnG ratR ratO one_nn _ (ratO.mul_nonneg _ _ hκ0 hκ0) _))
      (GapWilsonLim.pw_nnG ratR ratO one_nn _ (TMZ.nn_add ratR ratO _ _ one_nn hy) _)
  -- the clustering hypothesis of the gap step
  have hg := PlaqClus.gam_bound _ pz _ _ _ _ hpz ez hclN
  rw [bstar_eq] at hg
  have hcl := CSHcl.hcl_alg _ E M pz Zm (Bc κs y) u r ε k hpz hZm hBc hu hur hε hEq hM1 hεE hg
  cases ratO.le_total (ratR.add (Gc G h K β N c1 c2 c3 ν.idx d1 d2 d3 a (tm 0)) (ratR.add E E))
      (ratR.add (ratR.mul r (ratR.add (Gc G h K β N c1 c2 c3 ν.idx d1 d2 d3 a b) (ratR.add E E))) e) with
  | inl hle => exact hle
  | inr hc =>
    exact absurd (gap_cen G h hh hgrp hOX hN hB K β hβ N c1 c2 c3 ν.idx d1 d2 d3 h1 h2 h3 k1 k2 k3 hν0 hν4
      a b eab tm h0 k htm pz μ hpz ez hm1 hm2 E M B r (ratR.mul (ratR.mul (ratR.mul Zm Zm) Zm) (Bc κs y)) e
      hE hE0 hTE hM0 hM hj hC0B haB hδ1 hr he hcl hL hc) hsmall

end

end GapFix

#print axioms GapFix.bstar_eq
#print axioms GapFix.idx_ne0
#print axioms GapFix.gap_fixed
