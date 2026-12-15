/-
  ym/GapFixN — T45C-g5 step 6d(iii): the gap of ym/GapFix for all large truncation orders.  On a fixed periodic
  box, for a lower time a with mirror b and the chain times tm j = b − 2ʲ, with the end of the chain at
  tm(k+1) = a + D far from a in both directions (2(2ᵏ) + 2 < D, D + 2(2ᵏ) + 2 < 2H), under the strong-coupling
  hypotheses of GapWilsonLim, uniform bounds abs(Z_N(1)), abs(Z_N(w_a)) ≤ Z_m and the bounds M, B of the centred
  correlations at every order, and for E, τ, ε with (Z_m + Z_m)² τ ≤ E and Z_m³ ε ≤ E and the smallness
  ¬ (e^{2^{k+1}} ≤ δ (W_{k+1} + B^{2^{k+1}−1})), all bounds asked only from an order N3 on:
      ∃ N0, ∀ j,  Γ_a(b − 1) + 2E ≤ r (Γ_a(b) + 2E) + e    at order N0 + j.
  The order N0 is the larger of the clustering order (PlaqClus.clus_wT at ε) and the truncation order where
  T_N ≤ τ (TruncErr.T_small).
    abs_split     abs(z) ≤ Z_m ⇒ z = ±p_z with 0 ≤ p_z ≤ Z_m
    ecen_le       (p_z + μ)² T ≤ (Z_m + Z_m)² τ for p_z, μ ≤ Z_m and T ≤ τ (any sign of T)
    gap_eventually the statement above
  Lean 4 core only, no axioms.
-/
import ym.GapFix
import ym.TruncErr

namespace GapFixN

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP CSPlaq
  CSGap LinkIntegral Indep CSCenD GapWilson TorusDeg SiteSum

theorem abs_split (z Zm : Q) (h1 : ratO.le (ratR.neg Zm) z) (h2 : ratO.le z Zm) :
    ∃ pz, ratO.le ratR.zero pz ∧ ratO.le pz Zm ∧ (z = pz ∨ z = ratR.neg pz) := by
  obtain ⟨pz, hpz, ez⟩ := CSErrQ.absQ z
  refine ⟨pz, nn_of_eq (by unfold sub; lib_ring) hpz, ?_, ez⟩
  cases ez with
  | inl e => rw [← e]; exact h2
  | inr e =>
    rw [e] at h1
    exact nn_of_eq (by unfold sub; lib_ring) h1

theorem ecen_le (pz μ Zm T τ : Q) (hpz : ratO.le ratR.zero pz) (hpZ : ratO.le pz Zm) (hμ : ratO.le ratR.zero μ)
    (hμZ : ratO.le μ Zm) (hτ : ratO.le ratR.zero τ) (hT : ratO.le T τ) :
    ratO.le (ratR.mul (ratR.mul (ratR.add pz μ) (ratR.add pz μ)) T)
      (ratR.mul (ratR.mul (ratR.add Zm Zm) (ratR.add Zm Zm)) τ) := by
  have hs : ratO.le ratR.zero (ratR.add pz μ) := TMZ.nn_add ratR ratO _ _ hpz hμ
  have hS : ratO.le (ratR.add pz μ) (ratR.add Zm Zm) := ratO.add_le_add _ _ _ _ hpZ hμZ
  have m := GapWilsonLim.pw_mono' ratR ratO one_nn _ _ hs hS 2
  have e1 : LinkIntegral.pwR ratR (ratR.add pz μ) 2 = ratR.mul (ratR.add pz μ) (ratR.add pz μ) := by
    show ratR.mul (ratR.mul ratR.one (ratR.add pz μ)) (ratR.add pz μ) = _
    lib_ring
  have e2 : LinkIntegral.pwR ratR (ratR.add Zm Zm) 2 = ratR.mul (ratR.add Zm Zm) (ratR.add Zm Zm) := by
    show ratR.mul (ratR.mul ratR.one (ratR.add Zm Zm)) (ratR.add Zm Zm) = _
    lib_ring
  rw [e1, e2] at m
  have hsq := m
  have hs2 : ratO.le ratR.zero (ratR.mul (ratR.add pz μ) (ratR.add pz μ)) := ratO.mul_nonneg _ _ hs hs
  have hS2 : ratO.le ratR.zero (ratR.mul (ratR.add Zm Zm) (ratR.add Zm Zm)) := ratO.le_trans _ _ _ hs2 hsq
  cases ratO.le_total ratR.zero T with
  | inl hT0 =>
    exact ratO.le_trans _ _ _ (ratO.mul_le_mul_right _ _ _ hsq hT0)
      (RatioGap.le_of_sub ratR ratO _ _ (TMZ.nn_eq ratR ratO _ _ (by lib_ring)
        (ratO.mul_nonneg _ _ hS2 (TMZ.nn_sub_of_le ratR ratO _ _ hT))))
  | inr hT0 =>
    refine ratO.le_trans _ _ _ ?_ (ratO.mul_nonneg _ _ hS2 hτ)
    exact RatioGap.le_of_sub ratR ratO _ _ (TMZ.nn_eq ratR ratO _ _ (by lib_ring)
      (ratO.mul_nonneg _ _ hs2 (TMZ.nn_sub_of_le ratR ratO _ _ hT0)))

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
/-- **the gap of the centred plaquette correlation for all large orders** -/
theorem gap_eventually (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (hN : 0 < G.N)
    (hB : 0 < 2 * G.N * G.N) (K : Nat) (hL0 : 0 < nLinks (K + 1)) (P : Nat) (hP : (WilsonMatch.plaqL (K + 1)).length = P + 1)
    (β : Q) (hβ : ratPos.nn β) (c1 c2 c3 d1 d2 d3 : Nat) (ν : Dir) (hν : ν ≠ Dir.d0)
    (h1 : c1 < 2 * (K + 1)) (h2 : c2 < 2 * (K + 1)) (h3 : c3 < 2 * (K + 1)) (k1 : d1 < 2 * (K + 1))
    (k2 : d2 < 2 * (K + 1)) (k3 : d3 < 2 * (K + 1))
    (hdc : ∀ t, (site (K + 1) t c1 c2 c3).sh (K + 1) ν = site (K + 1) t d1 d2 d3)
    (a b : Nat) (eab : a + b + 1 = 2 * K + 2) (tm : Nat → Nat) (h0 : tm 0 + 1 = b)
    (k Dd : Nat) (htm : ∀ j, j < k + 1 → tm (j + 1) + (ee j + 1) = tm j) (eD : a + Dd = tm (k + 1))
    (hD1 : 2 * (ee k + 1) + 2 < Dd) (hD2 : Dd + (2 * (ee k + 1) + 2) < 2 * (K + 1))
    (mf κf : Nat → Q) (u x y ms κs : Q)
    (hmε : ∀ N, ratR.add (mf N) (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1)) = ratR.one)
    (hm1 : ∀ N, ratO.le (mf N) ratR.one) (hκ1 : ∀ N, ratO.le ratR.one (κf N)) (hκm : ∀ N, ratR.mul (κf N) (mf N) = ratR.one)
    (hms : ratO.le ratR.zero ms) (hms0 : ms ≠ ratR.zero) (hmsN : ∀ N, ratO.le ms (mf N)) (hκs : ∀ N, ratO.le (κf N) κs)
    (hu0 : ratO.le ratR.zero u) (hu1 : ratO.le u ratR.one) (hx : ratO.le ratR.zero x) (hy : ratO.le ratR.zero y)
    (hsm : ∀ N, ratO.le (ratR.mul (ratR.add (ratR.add (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1))
        (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1))) (ratR.mul (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1))
        (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1)))) (LinkIntegral.pwR ratR (ratR.mul (κf N) (κf N)) (4 * 24 + 1))) (ratR.mul u x))
    (hxy : ratO.le (ratR.mul x (LinkIntegral.pwR ratR (ratR.add ratR.one y) (4 * 24))) y)
    (N3 : Nat) (Zm : Q) (hZ1 : ∀ N, N3 ≤ N → ratO.le (ratR.neg Zm) (ZNG G h (K + 1) β (mpC oneQ) N))
    (hZ2 : ∀ N, N3 ≤ N → ratO.le (ZNG G h (K + 1) β (mpC oneQ) N) Zm)
    (hW1 : ∀ N, N3 ≤ N → ratO.le (ratR.neg Zm) (ZNG G h (K + 1) β (wT G.N (K + 1) a c1 c2 c3 ν.idx d1 d2 d3) N))
    (hW2 : ∀ N, N3 ≤ N → ratO.le (ZNG G h (K + 1) β (wT G.N (K + 1) a c1 c2 c3 ν.idx d1 d2 d3) N) Zm)
    (E M B r e ε τ : Q) (hE : ratPos.nn E) (hE0 : E ≠ ratR.zero) (hε : ratO.le ratR.zero ε) (hε0 : ε ≠ ratR.zero)
    (hτ : ratPos.nn τ) (hτ0 : τ ≠ ratR.zero)
    (hτE : ratO.le (ratR.mul (ratR.mul (ratR.add Zm Zm) (ratR.add Zm Zm)) τ) E)
    (hεE : ratO.le (ratR.mul (ratR.mul (ratR.mul Zm Zm) Zm) ε) E)
    (hM1 : ratO.le ratR.one M)
    (hM : ∀ N j, N3 ≤ N → j < k + 1 → ratO.le (Gc G h K β N c1 c2 c3 ν.idx d1 d2 d3 a (tm j)) M)
    (hj : ∀ j, j < k + 1 → a + (ee j + 1) < K + 1)
    (hC0B : ∀ N, N3 ≤ N → ratO.le (ratR.add (Gc G h K β N c1 c2 c3 ν.idx d1 d2 d3 a b) (ratR.add E E)) B)
    (haB : ∀ N j, N3 ≤ N → j ≤ k + 1 → ratO.le (ratR.add (Gc G h K β N c1 c2 c3 ν.idx d1 d2 d3 a (tm j)) (ratR.add E E)) B)
    (hδ1 : ratO.le (CSGapN.dE E M) ratR.one) (hr : ratO.le ratR.zero r) (hur : ratO.le u (ratR.mul r r))
    (he : ratO.le ratR.zero e)
    (hLm : ratO.le (ratR.mul r (ratR.mul (ratR.mul (ratR.mul Zm Zm) Zm) (GapFix.Bc κs y)))
      (ratR.mul (natR ratR (ee k + ee k + 2)) e))
    (hsmall : ¬ ratO.le (pwR ratR e (ee k + ee k + 2))
      (ratR.mul (CSGapN.dE E M) (ratR.add (CSErr.wErr ratR B (k + 1)) (pwR ratR B (ee (k + 1)))))) :
    ∃ N0, ∀ j,
    ratO.le (ratR.add (Gc G h K β (N0 + j) c1 c2 c3 ν.idx d1 d2 d3 a (tm 0)) (ratR.add E E))
      (ratR.add (ratR.mul r (ratR.add (Gc G h K β (N0 + j) c1 c2 c3 ν.idx d1 d2 d3 a b) (ratR.add E E))) e) := by
  have hβ' : ratO.le ratR.zero β := nn_of_eq (by unfold sub; lib_ring) hβ
  have um := CSChainD.u_mirror tm b h0 (k + 1) htm (k + 1) (Nat.le_refl _)
  have hbt : tm (k + 1) < b := Nat.le.intro (show tm (k + 1) + 1 + ee (k + 1) = b from
    (show tm (k + 1) + 1 + ee (k + 1) = tm (k + 1) + (ee (k + 1) + 1) by lib_nat).trans um)
  have hb2 : b ≤ 2 * (K + 1) := Nat.le.intro (show b + (a + 1) = 2 * (K + 1) from
    (show b + (a + 1) = a + b + 1 by lib_nat).trans eab)
  have hDa : a + Dd < 2 * (K + 1) := by rw [eD]; exact Nat.lt_of_lt_of_le hbt hb2
  obtain ⟨N1, hN1⟩ := PlaqClus.clus_wT G h hh hN K hL0 P hP β hβ' c1 c2 c3 d1 d2 d3 ν hν h1 h2 h3 a Dd hDa (hdc a)
    (hdc (a + Dd)) mf κf u x y ms κs (ee k + 1) hmε hm1 hκ1 hκm hms hms0 hmsN hκs hu0 hu1 hx hy hsm hxy hD1 hD2 ε hε hε0
  have hbP : ratPos.nn (ratR.mul β (LatBd.bA (K + 1))) := by
    have s := ExpProdTail.mul_le_l ratR ratO β hβ' (LatBd.bA_nn (K + 1))
    rw [show ratR.mul β ratR.zero = ratR.zero by generalize β = w; lib_ring] at s
    exact nn_of_eq (by unfold sub; lib_ring) s
  obtain ⟨N2, hN2⟩ := TruncErr.T_small (ratR.mul β (LatBd.bA (K + 1))) τ hbP hτ hτ0 1
  refine ⟨N1 + N2 + N3, fun j => ?_⟩
  have e1 : N1 + (N2 + N3 + j) = N1 + N2 + N3 + j := by lib_nat
  have e2 : N2 + (N1 + N3 + j) = N1 + N2 + N3 + j := by lib_nat
  have hc := hN1 (N2 + N3 + j)
  rw [e1, eD] at hc
  have hT : ratO.le (LatLimU.TN (K + 1) β (N1 + N2 + N3 + j)) τ := by
    have t := hN2 (N1 + N3 + j)
    rw [e2] at t
    exact t
  have hN3 : N3 ≤ N1 + N2 + N3 + j := Nat.le.intro (show N3 + (N1 + N2 + j) = N1 + N2 + N3 + j by lib_nat)
  obtain ⟨pz, hpz, hpZ, ez⟩ := abs_split _ Zm (hZ1 _ hN3) (hZ2 _ hN3)
  have hZm0 : ratO.le ratR.zero Zm := ratO.le_trans _ _ _ hpz hpZ
  have hτq : ratO.le ratR.zero τ := nn_of_eq (by unfold sub; lib_ring) hτ
  have hTE : ratO.le (Ecen K β (N1 + N2 + N3 + j) pz Zm) E :=
    ratO.le_trans _ _ _ (ecen_le pz Zm Zm _ τ hpz hpZ hZm0 (ratO.le_refl _) hτq hT) hτE
  have hκ : ratO.le ratR.one κs := ratO.le_trans _ _ _ (hκ1 0) (hκs 0)
  exact GapFix.gap_fixed G h hh hgrp hOX hN hB K β hβ (N1 + N2 + N3 + j) c1 c2 c3 d1 d2 d3 ν hν h1 h2 h3 k1 k2 k3
    a b eab tm h0 k htm pz Zm Zm hpz hpZ ez (hW1 _ hN3) (hW2 _ hN3) κs y u ε hκ hy hu0 hε E M B r e hE hE0 hTE hM1
    (fun j => hM _ j hN3) hj (hC0B _ hN3) (fun j => haB _ j hN3) hδ1 hr hur he hεE hc hLm hsmall

end

end GapFixN

#print axioms GapFixN.abs_split
#print axioms GapFixN.ecen_le
#print axioms GapFixN.gap_eventually
