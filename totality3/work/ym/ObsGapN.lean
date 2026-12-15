/-
  ym/ObsGapN — T45C-g5 step g5-8: ym/GapFixN.gap_eventually for an abstract time-indexed observable O (the
  hypotheses of ym/ObsCenD at every order) with an abstract eventual clustering bound hclE (constant B_c u^{2ᵏ} + ε,
  supplied for families of local observables by ym/ObsClus.clus_O): from some order on
      Γ_a(b − 1) + 2E ≤ r (Γ_a(b) + 2E) + e.
    gap_eventuallyO   the statement
  Lean 4 core only, no axioms.
-/
import ym.ObsGapFix
import ym.GapFixN

namespace ObsGapN

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP CSPlaq
  CSGap LinkIntegral Indep CSCenD GapWilson TorusDeg SiteSum ThetaDep LatVars GapFixN

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
/-- **the gap of the centred correlation of an abstract observable for all large orders** -/
theorem gap_eventuallyO (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (hN : 0 < G.N)
    (hB : 0 < 2 * G.N * G.N) (K : Nat)
    (β : Q) (hβ : ratPos.nn β) (O : Nat → MP) (w : Nat)
    (hV : ∀ t, t + w < K + 1 → VarsIn (PL G.N (K + 1)) (O t))
    (hθ : ∀ a b, a + w < K + 1 → a + b + 1 = 2 * K + 2 → PEq (subst (LatLim.sθL G.N (K + 1)) (O a)) (O b))
    (hBd : ∀ t, t < 2 * (K + 1) → BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks (K + 1))) ratR.one (O t))
    (hsym : ∀ N a1 a2 b1 b2 k, a1 + k = a2 → a2 + w < K + 1 → a1 + b1 + 1 = 2 * K + 2 → a2 + b2 + 1 = 2 * K + 2 →
      ZNG G h (K + 1) β (mpMul (O a1) (O b2)) N = ZNG G h (K + 1) β (mpMul (O a2) (O b1)) N)
    (hsh : ∀ N s k j i, s + k + w < K + 1 → j + k + w < K + 1 → i + (j + k) + 1 = 2 * K + 2 →
      ZNG G h (K + 1) β (mpMul (O s) (O i)) N = ZNG G h (K + 1) β (mpMul (O (s + k)) (O (i + k))) N)
    (hZ : ∀ N t, t + w < K + 1 → ZNG G h (K + 1) β (O t) N = ZNG G h (K + 1) β (O 0) N)
    (a b : Nat) (eab : a + b + 1 = 2 * K + 2) (tm : Nat → Nat) (st : Nat) (h0 : tm 0 + st = b)
    (k : Nat) (htm : ∀ j, j < k + 1 → tm (j + 1) + st * (ee j + 1) = tm j)
    (Bc u : Q) (hBc : ratO.le ratR.zero Bc) (hu0 : ratO.le ratR.zero u)
    (N3 : Nat) (Zm : Q) (hZ1 : ∀ N, N3 ≤ N → ratO.le (ratR.neg Zm) (ZNG G h (K + 1) β (mpC oneQ) N))
    (hZ2 : ∀ N, N3 ≤ N → ratO.le (ZNG G h (K + 1) β (mpC oneQ) N) Zm)
    (hW1 : ∀ N, N3 ≤ N → ratO.le (ratR.neg Zm) (ZNG G h (K + 1) β (O a) N))
    (hW2 : ∀ N, N3 ≤ N → ratO.le (ZNG G h (K + 1) β (O a) N) Zm)
    (E M B r e ε τ : Q) (hE : ratPos.nn E) (hE0 : E ≠ ratR.zero) (hε : ratO.le ratR.zero ε) (hε0 : ε ≠ ratR.zero)
    (hτ : ratPos.nn τ) (hτ0 : τ ≠ ratR.zero)
    (hτE : ratO.le (ratR.mul (ratR.mul (ratR.add Zm Zm) (ratR.add Zm Zm)) τ) E)
    (hεE : ratO.le (ratR.mul (ratR.mul (ratR.mul Zm Zm) Zm) ε) E)
    (hM1 : ratO.le ratR.one M)
    (hM : ∀ N j, N3 ≤ N → j < k + 1 → ratO.le (ObsCenD.GcO G h K β N O a (tm j)) M)
    (hj : ∀ j, j < k + 1 → a + st * (ee j + 1) + st * (ee j + 1) + w < K + 1)
    (hC0B : ∀ N, N3 ≤ N → ratO.le (ratR.add (ObsCenD.GcO G h K β N O a b) (ratR.add E E)) B)
    (haB : ∀ N j, N3 ≤ N → j ≤ k + 1 → ratO.le (ratR.add (ObsCenD.GcO G h K β N O a (tm j)) (ratR.add E E)) B)
    (hδ1 : ratO.le (CSGapN.dE E M) ratR.one) (hr : ratO.le ratR.zero r) (hur : ratO.le u (ratR.mul r r))
    (he : ratO.le ratR.zero e)
    (hLm : ratO.le (ratR.mul r (ratR.mul (ratR.mul (ratR.mul Zm Zm) Zm) Bc))
      (ratR.mul (natR ratR (ee k + ee k + 2)) e))
    (hsmall : ¬ ratO.le (pwR ratR e (ee k + ee k + 2))
      (ratR.mul (CSGapN.dE E M) (ratR.add (CSErr.wErr ratR B (k + 1)) (pwR ratR B (ee (k + 1))))))
    (hclE : ∃ N1, ∀ j, TMZ.AbsLe ratR ratO
      (ratR.mul (ratR.add (ratR.mul Bc (pwR ratR u (ee k + 1))) ε)
        (ratR.mul (ZNG G h (K + 1) β (mpC oneQ) (N1 + j)) (ZNG G h (K + 1) β (mpC oneQ) (N1 + j))))
      (ratR.add
        (ratR.add (ratR.mul (ZNG G h (K + 1) β (mpMul (O a) (O (tm (k + 1)))) (N1 + j)) (ZNG G h (K + 1) β (mpC oneQ) (N1 + j)))
          (ratR.neg (ratR.mul (ZNG G h (K + 1) β (O a) (N1 + j)) (ZNG G h (K + 1) β (O (tm (k + 1))) (N1 + j)))))
        (ratR.add (ratR.mul (ZNG G h (K + 1) β (mpMul (O a) (O (tm (k + 1)))) (N1 + j)) (ZNG G h (K + 1) β (mpC oneQ) (N1 + j)))
          (ratR.neg (ratR.mul (ZNG G h (K + 1) β (O a) (N1 + j)) (ZNG G h (K + 1) β (O (tm (k + 1))) (N1 + j))))))) :
    ∃ N0, ∀ j,
    ratO.le (ratR.add (ObsCenD.GcO G h K β (N0 + j) O a (tm 0)) (ratR.add E E))
      (ratR.add (ratR.mul r (ratR.add (ObsCenD.GcO G h K β (N0 + j) O a b) (ratR.add E E))) e) := by
  have hβ' : ratO.le ratR.zero β := nn_of_eq (by unfold sub; lib_ring) hβ
  obtain ⟨N1, hN1⟩ := hclE
  have hbP : ratPos.nn (ratR.mul β (LatBd.bA (K + 1))) := by
    have s := ExpProdTail.mul_le_l ratR ratO β hβ' (LatBd.bA_nn (K + 1))
    rw [show ratR.mul β ratR.zero = ratR.zero by generalize β = ww; lib_ring] at s
    exact nn_of_eq (by unfold sub; lib_ring) s
  obtain ⟨N2, hN2⟩ := TruncErr.T_small (ratR.mul β (LatBd.bA (K + 1))) τ hbP hτ hτ0 1
  refine ⟨N1 + N2 + N3, fun j => ?_⟩
  have e1 : N1 + (N2 + N3 + j) = N1 + N2 + N3 + j := by lib_nat
  have e2 : N2 + (N1 + N3 + j) = N1 + N2 + N3 + j := by lib_nat
  have hc := hN1 (N2 + N3 + j)
  rw [e1] at hc
  have hT : ratO.le (LatLimU.TN (K + 1) β (N1 + N2 + N3 + j)) τ := by
    have t := hN2 (N1 + N3 + j)
    rw [e2] at t
    exact t
  have h3 : N3 ≤ N1 + N2 + N3 + j := Nat.le.intro (show N3 + (N1 + N2 + j) = N1 + N2 + N3 + j by lib_nat)
  obtain ⟨pz, hpz, hpZ, ez⟩ := abs_split _ Zm (hZ1 _ h3) (hZ2 _ h3)
  have hZm0 : ratO.le ratR.zero Zm := ratO.le_trans _ _ _ hpz hpZ
  have hτq : ratO.le ratR.zero τ := nn_of_eq (by unfold sub; lib_ring) hτ
  have hTE : ratO.le (Ecen K β (N1 + N2 + N3 + j) pz Zm) E :=
    ratO.le_trans _ _ _ (ecen_le pz Zm Zm _ τ hpz hpZ hZm0 (ratO.le_refl _) hτq hT) hτE
  exact ObsGapFix.gap_fixedO G h hh hgrp hOX hN hB K β hβ (N1 + N2 + N3 + j) O w hV hθ hBd (hsym _) (hsh _) (hZ _)
    a b eab tm st h0 k htm pz Zm Zm hpz hpZ ez (hW1 _ h3) (hW2 _ h3) Bc u ε hBc hu0 hε E M B r e hE hE0 hTE hM1
    (fun j => hM _ j h3) hj (hC0B _ h3) (fun j => haB _ j h3) hδ1 hr hur he hεE hc hLm hsmall

end

end ObsGapN

#print axioms ObsGapN.gap_eventuallyO
