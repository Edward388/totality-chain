/-
  ym/ObsNormN — T45C-g5 step g5-8: ym/GapNormN.gap_norm_eventually for an abstract time-indexed observable O (the
  hypotheses of ym/ObsCenD at every order, |O t| ≤ 1) with an abstract eventual clustering bound (constant
  B_c u^{2ᵏ} + ε): for all large orders N, with z = Z_N(1) and the normalised correlations g = Γ/z³,
      g_a(b − 1) + 2E′ ≤ r (g_a(b) + 2E′) + e,
  with all constants independent of the box.
    gc_leO                 the normalised centred correlation of O is at most (1 + η) + (1 + η)²
    gap_norm_eventuallyO   the statement
  Lean 4 core only, no axioms.
-/
import ym.ObsNormFix
import ym.GapNormN

namespace ObsNormN

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP CSPlaq
  CSGap LinkIntegral Indep CSCenD GapWilson TorusDeg SiteSum ThetaDep LatVars GapNormN

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
theorem gc_leO (hN : 0 < G.N) (K : Nat) (hL0 : 0 < nLinks (K + 1)) (β : Q) (hβ : ratO.le ratR.zero β) (N : Nat)
    (O : Nat → MP)
    (hBd : ∀ t, t < 2 * (K + 1) → BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks (K + 1))) ratR.one (O t))
    (a t : Nat) (ha : a < 2 * (K + 1)) (ht : t < 2 * (K + 1)) (m : Q)
    (hmε : ratR.add m (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1)) = ratR.one)
    (hm : ratO.le ratR.zero m) (t0 η : Q)
    (hz : ratO.le ratR.zero (ZNG G h (K + 1) β (mpC oneQ) N)) (hz0 : ZNG G h (K + 1) β (mpC oneQ) N ≠ ratR.zero)
    (hTT : ratO.le (ZNAbs.TT (K + 1) β N) (ratR.mul t0 (ZNG G h (K + 1) β (mpC oneQ) N)))
    (h2t : ratO.le (ratR.add t0 t0) η) :
    ratO.le (ratR.mul (NormCen.i3 (ZNG G h (K + 1) β (mpC oneQ) N)) (ObsCenD.GcO G h K β N O a t))
      (ratR.add (ratR.add ratR.one η) (ratR.mul (ratR.add ratR.one η) (ratR.add ratR.one η))) := by
  have ba := hBd a ha
  have bt := hBd t ht
  have bp := GapWilsonZ.bd_pq G h hh (nLinks (K + 1)) _ _ ba bt
  have za := ZNAbs.zn_abs G h hh hN (K + 1) hL0 β hβ N m hmε hm _ ba
  have zt := ZNAbs.zn_abs G h hh hN (K + 1) hL0 β hβ N m hmε hm _ bt
  have zp := ZNAbs.zn_abs G h hh hN (K + 1) hL0 β hβ N m hmε hm _ bp
  have hT2 := two_le _ _ t0 η hz hTT h2t
  exact NormCen.gam_le _ _ _ _ _ η hz hz0 zp.2 za.1 za.2 zt.1 zt.2 hT2

include hh in
/-- **the normalised gap at all large truncation orders, with box-free constants** -/
theorem gap_norm_eventuallyO (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (hN : 0 < G.N)
    (hB : 0 < 2 * G.N * G.N) (K : Nat) (hL0 : 0 < nLinks (K + 1)) (P : Nat) (hP : (WilsonMatch.plaqL (K + 1)).length = P + 1)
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
    (c τc : Q) (hc : ratPos.nn c) (hc0 : c ≠ ratR.zero) (hτc : ratPos.nn τc) (hτc0 : τc ≠ ratR.zero)
    (hcτ : ratO.le (ratR.add c τc) (LinkIntegral.pwR ratR ms (WilsonMatch.plaqL (K + 1)).length))
    (t0 η E' ε r e : Q) (ht0 : ratPos.nn t0) (ht00 : t0 ≠ ratR.zero) (h2t : ratO.le (ratR.add t0 t0) η)
    (hE' : ratPos.nn E') (hE'0 : E' ≠ ratR.zero)
    (hEt : ratO.le (ratR.mul (ratR.mul (ratR.add (ratR.add ratR.one (ratR.add t0 t0)) (ratR.add ratR.one (ratR.add t0 t0)))
      (ratR.add (ratR.add ratR.one (ratR.add t0 t0)) (ratR.add ratR.one (ratR.add t0 t0)))) t0) E')
    (hε : ratO.le ratR.zero ε) (hε0 : ε ≠ ratR.zero) (hεE : ratO.le ε E')
    (hr : ratO.le ratR.zero r) (hur : ratO.le u (ratR.mul r r)) (he : ratO.le ratR.zero e)
    (hL : ratO.le (ratR.mul r Bc) (ratR.mul (natR ratR (ee k + ee k + 2)) e))
    (hj : ∀ j, j < k + 1 → a + st * (ee j + 1) + st * (ee j + 1) + w < K + 1)
    (hδ1 : ratO.le (CSGapN.dE E' (ratR.add (ratR.add ratR.one η) (ratR.mul (ratR.add ratR.one η) (ratR.add ratR.one η)))) ratR.one)
    (hsmall : ¬ ratO.le (pwR ratR e (ee k + ee k + 2))
      (ratR.mul (CSGapN.dE E' (ratR.add (ratR.add ratR.one η) (ratR.mul (ratR.add ratR.one η) (ratR.add ratR.one η)))) (ratR.add (CSErr.wErr ratR (ratR.add (ratR.add (ratR.add ratR.one η) (ratR.mul (ratR.add ratR.one η) (ratR.add ratR.one η))) (ratR.add E' E')) (k + 1))
        (pwR ratR (ratR.add (ratR.add (ratR.add ratR.one η) (ratR.mul (ratR.add ratR.one η) (ratR.add ratR.one η))) (ratR.add E' E')) (ee (k + 1))))))
    (hclE : ∃ N1, ∀ j, TMZ.AbsLe ratR ratO
      (ratR.mul (ratR.add (ratR.mul Bc (pwR ratR u (ee k + 1))) ε)
        (ratR.mul (ZNG G h (K + 1) β (mpC oneQ) (N1 + j)) (ZNG G h (K + 1) β (mpC oneQ) (N1 + j))))
      (ratR.add
        (ratR.add (ratR.mul (ZNG G h (K + 1) β (mpMul (O a) (O (tm (k + 1)))) (N1 + j)) (ZNG G h (K + 1) β (mpC oneQ) (N1 + j)))
          (ratR.neg (ratR.mul (ZNG G h (K + 1) β (O a) (N1 + j)) (ZNG G h (K + 1) β (O (tm (k + 1))) (N1 + j)))))
        (ratR.add (ratR.mul (ZNG G h (K + 1) β (mpMul (O a) (O (tm (k + 1)))) (N1 + j)) (ZNG G h (K + 1) β (mpC oneQ) (N1 + j)))
          (ratR.neg (ratR.mul (ZNG G h (K + 1) β (O a) (N1 + j)) (ZNG G h (K + 1) β (O (tm (k + 1))) (N1 + j))))))) :
    ∃ N0, ∀ j, ∀ Nn, Nn = N0 + j →
    ZNG G h (K + 1) β (mpC oneQ) Nn ≠ ratR.zero ∧
    ratO.le (ratR.add (ratR.mul (NormCen.i3 (ZNG G h (K + 1) β (mpC oneQ) Nn)) (ObsCenD.GcO G h K β Nn O a (tm 0))) (ratR.add E' E'))
      (ratR.add (ratR.mul r (ratR.add (ratR.mul (NormCen.i3 (ZNG G h (K + 1) β (mpC oneQ) Nn)) (ObsCenD.GcO G h K β Nn O a b)) (ratR.add E' E'))) e) := by
  have hβ' : ratO.le ratR.zero β := nn_of_eq (by unfold sub; lib_ring) hβ
  have um := ObsCenD.u_mirrorT tm b st h0 (k + 1) htm
  have hb2 : b < 2 * (K + 1) := Nat.le.intro (show b + 1 + a = 2 * (K + 1) from
    (show b + 1 + a = a + b + 1 by lib_nat).trans eab)
  have ha2 : a < 2 * (K + 1) := Nat.le.intro (show a + 1 + b = 2 * (K + 1) from
    (show a + 1 + b = a + b + 1 by lib_nat).trans eab)
  have htj : ∀ j, j ≤ k + 1 → tm j < 2 * (K + 1) := fun j hj' => by
    have e := um j hj'
    have l : tm j ≤ b := Nat.le.intro e
    exact Nat.lt_of_le_of_lt l hb2
  obtain ⟨N1, hN1⟩ := hclE
  have hct : ratPos.nn (ratR.mul c t0) := ratPos.nn_mul _ _ hc ht0
  have hct0 : ratR.mul c t0 ≠ ratR.zero := LibCRealOrd.mul_ne_zero' ratR ratPos ratOF hc0 ht00
  have hbP : ratPos.nn (ratR.mul β (LatBd.bA (K + 1))) := by
    have s := ExpProdTail.mul_le_l ratR ratO β hβ' (LatBd.bA_nn (K + 1))
    rw [show ratR.mul β ratR.zero = ratR.zero by generalize β = ww; lib_ring] at s
    exact nn_of_eq (by unfold sub; lib_ring) s
  obtain ⟨N2, hN2⟩ := TruncErr.T_small (ratR.mul β (LatBd.bA (K + 1))) (ratR.mul c t0) hbP hct hct0 1
  obtain ⟨N3, hN3⟩ := TruncErr.T_small β (ratR.mul c t0) hβ hct hct0 P
  obtain ⟨N4, hN4⟩ := ZLowN.z_eventually G h hh hN (K + 1) hL0 P hP β hβ mf ms hmε hms hmsN c τc hτc hτc0 hcτ
  refine ⟨N1 + N2 + N3 + N4, fun j Nn eN => ?_⟩
  have hcl := hN1 (N2 + N3 + N4 + j)
  rw [show N1 + (N2 + N3 + N4 + j) = Nn by rw [eN]; lib_nat] at hcl
  have hTN : ratO.le (LatLimU.TN (K + 1) β Nn) (ratR.mul c t0) := by
    have t := hN2 (N1 + N3 + N4 + j)
    rw [show N2 + (N1 + N3 + N4 + j) = Nn by rw [eN]; lib_nat] at t
    exact t
  have hTT' : ratO.le (ZNAbs.TT (K + 1) β Nn) (ratR.mul c t0) := by
    have t := hN3 (N1 + N2 + N4 + j)
    rw [show N3 + (N1 + N2 + N4 + j) = Nn by rw [eN]; lib_nat, ← hP] at t
    exact t
  have hzc : ratO.le c (ZNG G h (K + 1) β (mpC oneQ) Nn) := by
    have t := hN4 (N1 + N2 + N3 + j)
    rw [show N4 + (N1 + N2 + N3 + j) = Nn by rw [eN]; lib_nat] at t
    exact t
  have hc' : ratO.le ratR.zero c := nn_of_eq (by unfold sub; lib_ring) hc
  have hz : ratO.le ratR.zero (ZNG G h (K + 1) β (mpC oneQ) Nn) := ratO.le_trans _ _ _ hc' hzc
  have hz0 : (ZNG G h (K + 1) β (mpC oneQ) Nn) ≠ ratR.zero := LibCRealInv.ne_ge ratR ratPos ratOF ⟨hc, hc0⟩ hzc
  have ht0' : ratO.le ratR.zero t0 := nn_of_eq (by unfold sub; lib_ring) ht0
  have hct_z : ratO.le (ratR.mul c t0) (ratR.mul t0 (ZNG G h (K + 1) β (mpC oneQ) Nn)) :=
    RatioGap.le_of_sub ratR ratO _ _ (TMZ.nn_eq ratR ratO _ _ (by lib_ring)
      (ratO.mul_nonneg _ _ ht0' (TMZ.nn_sub_of_le ratR ratO _ _ hzc)))
  have hTN' := ratO.le_trans _ _ _ hTN hct_z
  have hTTz := ratO.le_trans _ _ _ hTT' hct_z
  have hTT0 : ratO.le ratR.zero (ZNAbs.TT (K + 1) β Nn) := GapWilsonN.T_nn β hβ' Nn _
  have hm0 : ratO.le ratR.zero (mf Nn) := ratO.le_trans _ _ _ hms (hmsN Nn)
  have ba := hBd a ha2
  have za := ZNAbs.zn_abs G h hh hN (K + 1) hL0 β hβ' Nn (mf Nn) (hmε Nn) hm0 _ ba
  have hsE := e_cube (ZNG G h (K + 1) β (mpC oneQ) Nn) E' hz0
  have hEq : ratO.le ratR.zero E' := nn_of_eq (by unfold sub; lib_ring) hE'
  have hEn : ratPos.nn (ratR.mul (ratR.mul (ratR.mul (ZNG G h (K + 1) β (mpC oneQ) Nn) (ZNG G h (K + 1) β (mpC oneQ) Nn)) (ZNG G h (K + 1) β (mpC oneQ) Nn)) E') := nn_of_eq (by first | (unfold sub; lib_ring) | lib_ring)
    (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ hz hz) hz) hEq)
  have hE0 : (ratR.mul (ratR.mul (ratR.mul (ZNG G h (K + 1) β (mpC oneQ) Nn) (ZNG G h (K + 1) β (mpC oneQ) Nn)) (ZNG G h (K + 1) β (mpC oneQ) Nn)) E') ≠ ratR.zero := LibCRealOrd.mul_ne_zero' ratR ratPos ratOF
    (LibCRealOrd.mul_ne_zero' ratR ratPos ratOF (LibCRealOrd.mul_ne_zero' ratR ratPos ratOF hz0 hz0) hz0) hE'0
  have hTE : ratO.le (CSCenD.Ecen K β Nn (ZNG G h (K + 1) β (mpC oneQ) Nn) (ratR.add (ZNG G h (K + 1) β (mpC oneQ) Nn) (ratR.add (ZNAbs.TT (K + 1) β Nn) (ZNAbs.TT (K + 1) β Nn)))) (ratR.mul (ratR.mul (ratR.mul (ZNG G h (K + 1) β (mpC oneQ) Nn) (ZNG G h (K + 1) β (mpC oneQ) Nn)) (ZNG G h (K + 1) β (mpC oneQ) Nn)) E') :=
    ecen_norm _ _ _ t0 E' hz ht0' hTT0 hTTz hTN' hEt
  have gcb : ∀ t, t < 2 * (K + 1) → ratO.le (ratR.mul (NormCen.i3 (ZNG G h (K + 1) β (mpC oneQ) Nn)) (ObsCenD.GcO G h K β Nn O a t)) (ratR.add (ratR.add ratR.one η) (ratR.mul (ratR.add ratR.one η) (ratR.add ratR.one η))) := fun t ht =>
    gc_leO G h hh hN K hL0 β hβ' Nn O hBd a t ha2 ht (mf Nn) (hmε Nn) hm0
      t0 η hz hz0 hTTz h2t
  have hM1 : ratO.le ratR.one (ratR.add (ratR.add ratR.one η) (ratR.mul (ratR.add ratR.one η) (ratR.add ratR.one η))) := by
    have hη : ratO.le ratR.zero η := ratO.le_trans _ _ _ (TMZ.nn_add ratR ratO _ _ ht0' ht0') h2t
    exact RatioGap.le_of_sub ratR ratO _ _ (TMZ.nn_eq ratR ratO _ _ (by lib_ring)
      (TMZ.nn_add ratR ratO _ _ hη (ratO.mul_nonneg _ _ (TMZ.nn_add ratR ratO _ _ one_nn hη) (TMZ.nn_add ratR ratO _ _ one_nn hη))))
  have addE : ∀ t, t < 2 * (K + 1) → ratO.le (ratR.add (ratR.mul (NormCen.i3 (ZNG G h (K + 1) β (mpC oneQ) Nn)) (ObsCenD.GcO G h K β Nn O a t)) (ratR.add (ratR.mul (NormCen.i3 (ZNG G h (K + 1) β (mpC oneQ) Nn)) (ratR.mul (ratR.mul (ratR.mul (ZNG G h (K + 1) β (mpC oneQ) Nn) (ZNG G h (K + 1) β (mpC oneQ) Nn)) (ZNG G h (K + 1) β (mpC oneQ) Nn)) E')) (ratR.mul (NormCen.i3 (ZNG G h (K + 1) β (mpC oneQ) Nn)) (ratR.mul (ratR.mul (ratR.mul (ZNG G h (K + 1) β (mpC oneQ) Nn) (ZNG G h (K + 1) β (mpC oneQ) Nn)) (ZNG G h (K + 1) β (mpC oneQ) Nn)) E'))))
      (ratR.add (ratR.add (ratR.add ratR.one η) (ratR.mul (ratR.add ratR.one η) (ratR.add ratR.one η))) (ratR.add E' E')) := fun t ht => by
    rw [hsE]
    exact ratO.add_le_add _ _ _ _ (gcb t ht) (ratO.le_refl _)
  have g := ObsNormFix.gap_norm_fixedO G h hh hgrp hOX hN hB K β hβ Nn O w hV hθ hBd (hsym _) (hsh _) (hZ _)
    a b eab tm st h0 k htm _ hz hz0 za.1 za.2 Bc u ε hBc hu0 hε
    (ratR.mul (ratR.mul (ratR.mul (ZNG G h (K + 1) β (mpC oneQ) Nn) (ZNG G h (K + 1) β (mpC oneQ) Nn)) (ZNG G h (K + 1) β (mpC oneQ) Nn)) E') (ratR.add (ratR.add ratR.one η) (ratR.mul (ratR.add ratR.one η) (ratR.add ratR.one η))) (ratR.add (ratR.add (ratR.add ratR.one η) (ratR.mul (ratR.add ratR.one η) (ratR.add ratR.one η))) (ratR.add E' E')) r e hEn hE0 hTE hM1
    (fun j hjk => gcb _ (htj j (Nat.le_of_lt hjk))) hj (addE b hb2) (fun j hjk => addE _ (htj j hjk))
    (by rw [hsE]; exact hδ1) hr hur he (by rw [hsE]; exact hεE) hcl hL (by rw [hsE]; exact hsmall)
  rw [hsE] at g
  exact ⟨hz0, g⟩

end

end ObsNormN

#print axioms ObsNormN.gc_leO
#print axioms ObsNormN.gap_norm_eventuallyO
