/-
  ym/ObsClose — T45C-g5 step g5-8: ym/GapClose.gap_close for an abstract time-indexed observable O (hypotheses of
  ym/ObsCenD at every order, |O t| ≤ 1) whose connected correlation clusters with constant B_c u^{2ᵏ} + ε for every
  ε > 0 (hclA; ym/ObsClus.clus_O for families of local observables): given the gap factor r and the error
  0 < e ≤ 1 with r B_c ≤ 2^{k+1} e, there is 0 < E′ ≤ 1 such that at all large orders
      g_a(b − 1) + 2E′ ≤ r (g_a(b) + 2E′) + e,     g = Γ/Z_N(1)³.
    gap_closeO   the statement
  Lean 4 core only, no axioms.
-/
import ym.ObsNormN
import ym.GapClose

namespace ObsClose

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP CSPlaq
  CSGap LinkIntegral Indep CSCenD GapWilson TorusDeg SiteSum GapNormN GapClose ThetaDep LatVars

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
/-- **the normalised gap of an abstract observable with all auxiliary constants chosen** -/
theorem gap_closeO (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (hN : 0 < G.N)
    (hB : 0 < 2 * G.N * G.N) (K : Nat) (hL0 : 0 < nLinks (K + 1)) (P : Nat) (hP' : (WilsonMatch.plaqL (K + 1)).length = P + 1)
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
    (mf : Nat → Q) (ms : Q)
    (hmε : ∀ N, ratR.add (mf N) (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1)) = ratR.one)
    (hms : ratO.le ratR.zero ms) (hmsN : ∀ N, ratO.le ms (mf N))
    (Bc u : Q) (hBc : ratO.le ratR.zero Bc) (hu0 : ratO.le ratR.zero u)
    (hclA : ∀ ε, ratO.le ratR.zero ε → ε ≠ ratR.zero → ∃ N1, ∀ j, TMZ.AbsLe ratR ratO
      (ratR.mul (ratR.add (ratR.mul Bc (pwR ratR u (ee k + 1))) ε)
        (ratR.mul (ZNG G h (K + 1) β (mpC oneQ) (N1 + j)) (ZNG G h (K + 1) β (mpC oneQ) (N1 + j))))
      (ratR.add
        (ratR.add (ratR.mul (ZNG G h (K + 1) β (mpMul (O a) (O (tm (k + 1)))) (N1 + j)) (ZNG G h (K + 1) β (mpC oneQ) (N1 + j)))
          (ratR.neg (ratR.mul (ZNG G h (K + 1) β (O a) (N1 + j)) (ZNG G h (K + 1) β (O (tm (k + 1))) (N1 + j)))))
        (ratR.add (ratR.mul (ZNG G h (K + 1) β (mpMul (O a) (O (tm (k + 1)))) (N1 + j)) (ZNG G h (K + 1) β (mpC oneQ) (N1 + j)))
          (ratR.neg (ratR.mul (ZNG G h (K + 1) β (O a) (N1 + j)) (ZNG G h (K + 1) β (O (tm (k + 1))) (N1 + j)))))))
    (c τc : Q) (hc' : ratPos.nn c) (hc0 : c ≠ ratR.zero) (hτc : ratPos.nn τc) (hτc0 : τc ≠ ratR.zero)
    (hcτ : ratO.le (ratR.add c τc) (LinkIntegral.pwR ratR ms (WilsonMatch.plaqL (K + 1)).length))
    (r e : Q) (hr : ratO.le ratR.zero r) (hur : ratO.le u (ratR.mul r r)) (he : ratO.le ratR.zero e) (he0 : e ≠ ratR.zero) (he1 : ratO.le e ratR.one)
    (hLg : ratO.le (ratR.mul r Bc) (ratR.mul (natR ratR (ee k + ee k + 2)) e))
    (hj : ∀ j, j < k + 1 → a + st * (ee j + 1) + st * (ee j + 1) + w < K + 1) :
    ∃ E', ratPos.nn E' ∧ E' ≠ ratR.zero ∧ ratO.le E' ratR.one ∧ ∃ N0, ∀ j, ∀ Nn, Nn = N0 + j →
    ZNG G h (K + 1) β (mpC oneQ) Nn ≠ ratR.zero ∧
    ratO.le (ratR.add (ratR.mul (NormCen.i3 (ZNG G h (K + 1) β (mpC oneQ) Nn)) (ObsCenD.GcO G h K β Nn O a (tm 0))) (ratR.add E' E'))
      (ratR.add (ratR.mul r (ratR.add (ratR.mul (NormCen.i3 (ZNG G h (K + 1) β (mpC oneQ) Nn)) (ObsCenD.GcO G h K β Nn O a b)) (ratR.add E' E'))) e) := by
  have hP0 : (pwR ratR e (ee k + ee k + 2)) ≠ ratR.zero := pw_ne e he0 _
  have hP : ratO.le ratR.zero (pwR ratR e (ee k + ee k + 2)) := GapIterR.pw_nn e he _
  have hPn : ratPos.nn (pwR ratR e (ee k + ee k + 2)) := nn_of_eq (by unfold sub; lib_ring) hP
  have hP1 : ratO.le (pwR ratR e (ee k + ee k + 2)) ratR.one := pw_le_one e he he1 _
  have h2 : ratO.le ratR.zero (ratR.add ratR.one ratR.one) := TMZ.nn_add ratR ratO _ _ one_nn one_nn
  have hM : ratO.le ratR.zero M6 := TMZ.nn_add ratR ratO _ _ h2 (ratO.mul_nonneg _ _ h2 h2)
  have hM2 : ratO.le ratR.zero M8 := TMZ.nn_add ratR ratO _ _ hM h2
  have hX0 : ratO.le ratR.zero (X0 k) :=
    TMZ.nn_add ratR ratO _ _ (CSErr.wErr_nn ratR ratO one_nn _ hM2 _) (GapIterR.pw_nn _ hM2 _)
  have h4 : ratO.le ratR.zero (ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) := TMZ.nn_add ratR ratO _ _ h2 h2
  have hL : ratO.le ratR.zero (Lc k) := ratO.mul_nonneg _ _ (TMZ.nn_add ratR ratO _ _ hM one_nn)
    (TMZ.nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ hX0 (TMZ.nn_add ratR ratO _ _ h4 h4)) h4)
  obtain ⟨E, hEn, hE0, hE1, hLE⟩ := GapPick.pick (Lc k) (pwR ratR e (ee k + ee k + 2)) hL hPn hP0
  have hE : ratO.le ratR.zero E := nn_of_eq (by unfold sub; lib_ring) hEn
  obtain ⟨t0, ht0, ht00, h2t, hEt⟩ := GapT0.t0_pick E hEn hE0 hE1
  -- the E-linear condition of GapSmall and dE ≤ 1
  have hc4 : ratO.le ratR.zero (ratR.mul (ratR.mul (ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) (ratR.add M6 ratR.one)) E) :=
    ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ h4 (TMZ.nn_add ratR ratO _ _ hM one_nn)) hE
  have hcL : ratO.le (ratR.add
        (ratR.mul (ratR.mul (ratR.add (ratR.add E E) (ratR.add E E)) (ratR.add M6 ratR.one)) (X0 k))
        (ratR.mul (ratR.mul (ratR.add (ratR.add E E) (ratR.add E E)) (ratR.add M6 ratR.one)) (X0 k)))
      (ratR.mul (Lc k) E) := by
    refine RatioGap.le_of_sub ratR ratO _ _ (TMZ.nn_eq ratR ratO _ _ ?_ hc4)
    unfold Lc
    generalize (X0 k) = xw
    lib_ring
  have hc := ratO.le_trans _ _ _ hcL hLE
  have hdL : ratO.le (ratR.mul (ratR.add (ratR.add E E) (ratR.add E E)) (ratR.add M6 ratR.one)) (ratR.mul (Lc k) E) := by
    have hw : ratO.le ratR.zero (ratR.mul (ratR.mul (ratR.mul (ratR.add M6 ratR.one) (X0 k)) (ratR.add (ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) (ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)))) E) :=
      ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (TMZ.nn_add ratR ratO _ _ hM one_nn) hX0)
        (TMZ.nn_add ratR ratO _ _ h4 h4)) hE
    refine RatioGap.le_of_sub ratR ratO _ _ (TMZ.nn_eq ratR ratO _ _ ?_ hw)
    unfold Lc
    generalize (X0 k) = xw
    lib_ring
  have hδ1 : ratO.le (CSGapN.dE E M6) ratR.one :=
    ratO.le_trans _ _ _ (GapSmall.dE_le E M6 hE hE1)
      (ratO.le_trans _ _ _ hdL (ratO.le_trans _ _ _ hLE hP1))
  have hsmall := GapSmall.gap_small M6 E (pwR ratR e (ee k + ee k + 2)) (k + 1) (ee (k + 1)) hM hE hE1 hP hP0 hc
  refine ⟨E, hEn, hE0, hE1, ?_⟩
  exact ObsNormN.gap_norm_eventuallyO G h hh hgrp hOX hN hB K hL0 P hP' β hβ O w hV hθ hBd hsym hsh hZ
    a b eab tm st h0 k htm mf ms hmε hms hmsN Bc u hBc hu0
    c τc hc' hc0 hτc hτc0 hcτ t0 ratR.one E E r e ht0 ht00 h2t hEn hE0 hEt hE hE0 (ratO.le_refl E)
    hr hur he hLg hj hδ1 hsmall (hclA E hE hE0)

end

end ObsClose

#print axioms ObsClose.gap_closeO
