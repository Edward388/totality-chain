/-
  ym/ObsGapFix — T45C-g5 step g5-8: ym/GapFix.gap_fixed for an abstract time-indexed observable O (hypotheses of
  ym/ObsCenD) with an abstract clustering constant B_c u^R (B_c ≥ 0): if the clustering bound
      |2 (Z(O a O t) Z(1) − Z(O a) Z(O t))| ≤ (B_c u^{2ᵏ} + ε) Z(1)²      (t = tm(k+1))
  holds at order N and the error is small, then
      Γ_a(b − 1) + 2E ≤ r (Γ_a(b) + 2E) + e.
  For the family of a local observable (ym/ObsClus) B_c = 4 (κ²)^{s_n} (1 + y)^{s_n}.
    gap_fixedO   the statement
  Lean 4 core only, no axioms.
-/
import ym.ObsCenD
import ym.PlaqClus
import ym.CSHcl

namespace ObsGapFix

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP CSPlaq
  CSGap LinkIntegral Indep CSCenD ThetaDep LatVars

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
/-- **the gap of the centred correlation of an abstract observable at a fixed order** -/
theorem gap_fixedO (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (hN : 0 < G.N) (hB : 0 < 2 * G.N * G.N)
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
    (pz μ Zm : Q) (hpz : ratO.le ratR.zero pz) (hZm : ratO.le pz Zm)
    (ez : ZNG G h (K + 1) β (mpC oneQ) N = pz ∨ ZNG G h (K + 1) β (mpC oneQ) N = ratR.neg pz)
    (hm1 : ratO.le (ratR.neg μ) (ZNG G h (K + 1) β (O a) N))
    (hm2 : ratO.le (ZNG G h (K + 1) β (O a) N) μ)
    (Bc u ε : Q) (hBc : ratO.le ratR.zero Bc) (hu : ratO.le ratR.zero u) (hε : ratO.le ratR.zero ε)
    (E M B r e : Q) (hE : ratPos.nn E) (hE0 : E ≠ ratR.zero) (hTE : ratO.le (Ecen K β N pz μ) E)
    (hM1 : ratO.le ratR.one M)
    (hM : ∀ j, j < k + 1 → ratO.le (ObsCenD.GcO G h K β N O a (tm j)) M)
    (hj : ∀ j, j < k + 1 → a + st * (ee j + 1) + st * (ee j + 1) + w < K + 1)
    (hC0B : ratO.le (ratR.add (ObsCenD.GcO G h K β N O a b) (ratR.add E E)) B)
    (haB : ∀ j, j ≤ k + 1 → ratO.le (ratR.add (ObsCenD.GcO G h K β N O a (tm j)) (ratR.add E E)) B)
    (hδ1 : ratO.le (CSGapN.dE E M) ratR.one) (hr : ratO.le ratR.zero r) (hur : ratO.le u (ratR.mul r r))
    (he : ratO.le ratR.zero e)
    (hεE : ratO.le (ratR.mul (ratR.mul (ratR.mul Zm Zm) Zm) ε) E)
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
    (hL : ratO.le (ratR.mul r (ratR.mul (ratR.mul (ratR.mul Zm Zm) Zm) Bc))
      (ratR.mul (natR ratR (ee k + ee k + 2)) e))
    (hsmall : ¬ ratO.le (pwR ratR e (ee k + ee k + 2))
      (ratR.mul (CSGapN.dE E M) (ratR.add (CSErr.wErr ratR B (k + 1)) (pwR ratR B (ee (k + 1)))))) :
    ratO.le (ratR.add (ObsCenD.GcO G h K β N O a (tm 0)) (ratR.add E E))
      (ratR.add (ratR.mul r (ratR.add (ObsCenD.GcO G h K β N O a b) (ratR.add E E))) e) := by
  have hM0 : ratO.le ratR.zero M := ratO.le_trans _ _ _ one_nn hM1
  have hEq : ratO.le ratR.zero E := nn_of_eq (by unfold sub; lib_ring) hE
  -- the clustering hypothesis of the gap step
  have hg := PlaqClus.gam_bound _ pz _ _ _ _ hpz ez hclN
  have hcl := CSHcl.hcl_alg _ E M pz Zm Bc u r ε k hpz hZm hBc hu hur hε hEq hM1 hεE hg
  cases ratO.le_total (ratR.add (ObsCenD.GcO G h K β N O a (tm 0)) (ratR.add E E))
      (ratR.add (ratR.mul r (ratR.add (ObsCenD.GcO G h K β N O a b) (ratR.add E E))) e) with
  | inl hle => exact hle
  | inr hc =>
    exact absurd (ObsCenD.gap_cen G h hh hgrp hOX hN hB K β hβ N O w hV hθ hBd hsym hsh hZ
      a b eab tm st h0 k htm pz μ hpz ez hm1 hm2 E M B r (ratR.mul (ratR.mul (ratR.mul Zm Zm) Zm) Bc) e
      hE hE0 hTE hM0 hM hj hC0B haB hδ1 hr he hcl hL hc) hsmall

end

end ObsGapFix

#print axioms ObsGapFix.gap_fixedO
