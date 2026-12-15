/-
  ym/GapNormN — T45C-g5 step 7 (part 1, algebra): the error bookkeeping for the normalised gap at all large orders.
  With z = Z_N(1) > 0 the centring error E of ym/CSCenD is taken as E = z³ E′, so that the normalised error is
  s E = E′ (s = 1/z³), and the hypothesis (p_z + μ)² T_N ≤ E of the chain follows from T_N, T′_N ≤ t₀ z when
  μ = z + 2T′_N (the bound of ym/ZNAbs) and (2A)² t₀ ≤ E′, A = 1 + 2t₀.
    e_cube     (1/z³)(z³ E′) = E′
    ecen_norm  (z + μ)² T ≤ z³ E′ under the hypotheses above
    two_le     T′ ≤ t₀ z, 2 t₀ ≤ η, z ≥ 0 ⇒ 2T′ ≤ η z
    gc_le      the normalised centred correlation of two time-like plaquettes is at most (1 + η) + (1 + η)²
               at an order where Z_N(1) > 0 and T′_N ≤ t₀ z (ZNAbs.zn_abs and NormCen.gam_le)
    gap_norm_eventually  for all large orders N, with z = Z_N(1) and the normalised correlations g = Γ/z³:
               g_a(b − 1) + 2E′ ≤ r (g_a(b) + 2E′) + e, all constants (E′, M = (1+η)+(1+η)², B = M + 2E′, r, e)
               independent of the box; Z_N(1) ≥ c from ZLowN.z_eventually, T_N, T′_N ≤ c t₀ from TruncErr.T_small
  Lean 4 core only, no axioms.
-/
import ym.GapNormFix
import ym.GapFixN
import ym.ZNAbs
import ym.ZLowN
import lib.CRealInv

namespace GapNormN

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP CSPlaq
  CSGap LinkIntegral Indep CSCenD GapWilson TorusDeg SiteSum

theorem e_cube (z E : Q) (hz0 : z ≠ ratR.zero) :
    ratR.mul (NormCen.i3 z) (ratR.mul (ratR.mul (ratR.mul z z) z) E) = E := by
  have q := NormCen.cube_inv z E hz0
  refine Eq.trans ?_ q
  generalize NormCen.i3 z = j
  lib_ring

theorem ecen_norm (z TT T t0 E : Q) (hz : ratO.le ratR.zero z) (ht0 : ratO.le ratR.zero t0)
    (hTT0 : ratO.le ratR.zero TT) (hTT : ratO.le TT (ratR.mul t0 z)) (hT : ratO.le T (ratR.mul t0 z))
    (hE : ratO.le (ratR.mul (ratR.mul (ratR.add (ratR.add ratR.one (ratR.add t0 t0)) (ratR.add ratR.one (ratR.add t0 t0)))
      (ratR.add (ratR.add ratR.one (ratR.add t0 t0)) (ratR.add ratR.one (ratR.add t0 t0)))) t0) E) :
    ratO.le (ratR.mul (ratR.mul (ratR.add z (ratR.add z (ratR.add TT TT))) (ratR.add z (ratR.add z (ratR.add TT TT)))) T)
      (ratR.mul (ratR.mul (ratR.mul z z) z) E) := by
  have hA : ratO.le z (ratR.mul z (ratR.add ratR.one (ratR.add t0 t0))) :=
    RatioGap.le_of_sub ratR ratO _ _ (TMZ.nn_eq ratR ratO _ _ (by lib_ring)
      (ratO.mul_nonneg _ _ hz (TMZ.nn_add ratR ratO _ _ ht0 ht0)))
  have hμ0 : ratO.le ratR.zero (ratR.add z (ratR.add TT TT)) :=
    TMZ.nn_add ratR ratO _ _ hz (TMZ.nn_add ratR ratO _ _ hTT0 hTT0)
  have hμ : ratO.le (ratR.add z (ratR.add TT TT)) (ratR.mul z (ratR.add ratR.one (ratR.add t0 t0))) := by
    have d := TMZ.nn_sub_of_le ratR ratO _ _ hTT
    exact RatioGap.le_of_sub ratR ratO _ _ (TMZ.nn_eq ratR ratO _ _ (by lib_ring) (TMZ.nn_add ratR ratO _ _ d d))
  have hτ : ratO.le ratR.zero (ratR.mul t0 z) := ratO.mul_nonneg _ _ ht0 hz
  have c := GapFixN.ecen_le z (ratR.add z (ratR.add TT TT)) (ratR.mul z (ratR.add ratR.one (ratR.add t0 t0))) T
    (ratR.mul t0 z) hz hA hμ0 hμ hτ hT
  refine ratO.le_trans _ _ _ c ?_
  have z3 : ratO.le ratR.zero (ratR.mul (ratR.mul z z) z) := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ hz hz) hz
  have m := ratO.mul_nonneg _ _ z3 (TMZ.nn_sub_of_le ratR ratO _ _ hE)
  exact RatioGap.le_of_sub ratR ratO _ _ (TMZ.nn_eq ratR ratO _ _ (by lib_ring) m)

theorem two_le (z TT t0 η : Q) (hz : ratO.le ratR.zero z) (hTT : ratO.le TT (ratR.mul t0 z))
    (h2 : ratO.le (ratR.add t0 t0) η) : ratO.le (ratR.add TT TT) (ratR.mul η z) := by
  have d := TMZ.nn_sub_of_le ratR ratO _ _ hTT
  have m := ratO.mul_nonneg _ _ (TMZ.nn_sub_of_le ratR ratO _ _ h2) hz
  exact RatioGap.le_of_sub ratR ratO _ _ (TMZ.nn_eq ratR ratO _ _ (by lib_ring) (TMZ.nn_add ratR ratO _ _ (TMZ.nn_add ratR ratO _ _ d d) m))

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
theorem gc_le (hN : 0 < G.N) (K : Nat) (hL0 : 0 < nLinks (K + 1)) (β : Q) (hβ : ratO.le ratR.zero β) (N : Nat)
    (c1 c2 c3 ν d1 d2 d3 : Nat) (h1 : c1 < 2 * (K + 1)) (h2 : c2 < 2 * (K + 1)) (h3 : c3 < 2 * (K + 1))
    (k1 : d1 < 2 * (K + 1)) (k2 : d2 < 2 * (K + 1)) (k3 : d3 < 2 * (K + 1)) (hν : ν < 4)
    (a t : Nat) (ha : a < 2 * (K + 1)) (ht : t < 2 * (K + 1)) (m : Q)
    (hmε : ratR.add m (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1)) = ratR.one)
    (hm : ratO.le ratR.zero m) (t0 η : Q)
    (hz : ratO.le ratR.zero (ZNG G h (K + 1) β (mpC oneQ) N)) (hz0 : ZNG G h (K + 1) β (mpC oneQ) N ≠ ratR.zero)
    (hTT : ratO.le (ZNAbs.TT (K + 1) β N) (ratR.mul t0 (ZNG G h (K + 1) β (mpC oneQ) N)))
    (h2t : ratO.le (ratR.add t0 t0) η) :
    ratO.le (ratR.mul (NormCen.i3 (ZNG G h (K + 1) β (mpC oneQ) N)) (CSCenD.Gc G h K β N c1 c2 c3 ν d1 d2 d3 a t))
      (ratR.add (ratR.add ratR.one η) (ratR.mul (ratR.add ratR.one η) (ratR.add ratR.one η))) := by
  have ba := CSPlaq.bd_wT G h hh (K + 1) a c1 c2 c3 ν d1 d2 d3 hN ha h1 h2 h3 k1 k2 k3 hν
  have bt := CSPlaq.bd_wT G h hh (K + 1) t c1 c2 c3 ν d1 d2 d3 hN ht h1 h2 h3 k1 k2 k3 hν
  have bp := GapWilsonZ.bd_pq G h hh (nLinks (K + 1)) _ _ ba bt
  have za := ZNAbs.zn_abs G h hh hN (K + 1) hL0 β hβ N m hmε hm _ ba
  have zt := ZNAbs.zn_abs G h hh hN (K + 1) hL0 β hβ N m hmε hm _ bt
  have zp := ZNAbs.zn_abs G h hh hN (K + 1) hL0 β hβ N m hmε hm _ bp
  have hT2 := two_le _ _ t0 η hz hTT h2t
  exact NormCen.gam_le _ _ _ _ _ η hz hz0 zp.2 za.1 za.2 zt.1 zt.2 hT2

include hh in
/-- **the normalised gap at all large truncation orders, with box-free constants** -/
theorem gap_norm_eventually (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (hN : 0 < G.N)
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
    (c τc : Q) (hc : ratPos.nn c) (hc0 : c ≠ ratR.zero) (hτc : ratPos.nn τc) (hτc0 : τc ≠ ratR.zero)
    (hcτ : ratO.le (ratR.add c τc) (LinkIntegral.pwR ratR ms (WilsonMatch.plaqL (K + 1)).length))
    (t0 η E' ε r e : Q) (ht0 : ratPos.nn t0) (ht00 : t0 ≠ ratR.zero) (h2t : ratO.le (ratR.add t0 t0) η)
    (hE' : ratPos.nn E') (hE'0 : E' ≠ ratR.zero)
    (hEt : ratO.le (ratR.mul (ratR.mul (ratR.add (ratR.add ratR.one (ratR.add t0 t0)) (ratR.add ratR.one (ratR.add t0 t0)))
      (ratR.add (ratR.add ratR.one (ratR.add t0 t0)) (ratR.add ratR.one (ratR.add t0 t0)))) t0) E')
    (hε : ratO.le ratR.zero ε) (hε0 : ε ≠ ratR.zero) (hεE : ratO.le ε E')
    (hr : ratO.le ratR.zero r) (hur : ratO.le u (ratR.mul r r)) (he : ratO.le ratR.zero e)
    (hL : ratO.le (ratR.mul r (GapFix.Bc κs y)) (ratR.mul (natR ratR (ee k + ee k + 2)) e))
    (hj : ∀ j, j < k + 1 → a + (ee j + 1) < K + 1)
    (hδ1 : ratO.le (CSGapN.dE E' (ratR.add (ratR.add ratR.one η) (ratR.mul (ratR.add ratR.one η) (ratR.add ratR.one η)))) ratR.one)
    (hsmall : ¬ ratO.le (pwR ratR e (ee k + ee k + 2))
      (ratR.mul (CSGapN.dE E' (ratR.add (ratR.add ratR.one η) (ratR.mul (ratR.add ratR.one η) (ratR.add ratR.one η)))) (ratR.add (CSErr.wErr ratR (ratR.add (ratR.add (ratR.add ratR.one η) (ratR.mul (ratR.add ratR.one η) (ratR.add ratR.one η))) (ratR.add E' E')) (k + 1))
        (pwR ratR (ratR.add (ratR.add (ratR.add ratR.one η) (ratR.mul (ratR.add ratR.one η) (ratR.add ratR.one η))) (ratR.add E' E')) (ee (k + 1)))))) :
    ∃ N0, ∀ j, ∀ Nn, Nn = N0 + j →
    ZNG G h (K + 1) β (mpC oneQ) Nn ≠ ratR.zero ∧
    ratO.le (ratR.add (ratR.mul (NormCen.i3 (ZNG G h (K + 1) β (mpC oneQ) Nn)) (Gc G h K β Nn c1 c2 c3 ν.idx d1 d2 d3 a (tm 0))) (ratR.add E' E'))
      (ratR.add (ratR.mul r (ratR.add (ratR.mul (NormCen.i3 (ZNG G h (K + 1) β (mpC oneQ) Nn)) (Gc G h K β Nn c1 c2 c3 ν.idx d1 d2 d3 a b)) (ratR.add E' E'))) e) := by
  have hβ' : ratO.le ratR.zero β := nn_of_eq (by unfold sub; lib_ring) hβ
  obtain ⟨hν0, hν4⟩ := GapFix.idx_ne0 ν hν
  have um := CSChainD.u_mirror tm b h0 (k + 1) htm
  have hbt : tm (k + 1) < b := Nat.le.intro (show tm (k + 1) + 1 + ee (k + 1) = b from
    (show tm (k + 1) + 1 + ee (k + 1) = tm (k + 1) + (ee (k + 1) + 1) by lib_nat).trans (um (k + 1) (Nat.le_refl _)))
  have hb2 : b < 2 * (K + 1) := Nat.le.intro (show b + 1 + a = 2 * (K + 1) from
    (show b + 1 + a = a + b + 1 by lib_nat).trans eab)
  have ha2 : a < 2 * (K + 1) := Nat.le.intro (show a + 1 + b = 2 * (K + 1) from
    (show a + 1 + b = a + b + 1 by lib_nat).trans eab)
  have htj : ∀ j, j ≤ k + 1 → tm j < 2 * (K + 1) := fun j hj' => by
    have e := um j hj'
    have l : tm j < b := Nat.le.intro (show tm j + 1 + ee j = b from
      (show tm j + 1 + ee j = tm j + (ee j + 1) by lib_nat).trans e)
    exact Nat.lt_trans l hb2
  have hDa : a + Dd < 2 * (K + 1) := by rw [eD]; exact htj (k + 1) (Nat.le_refl _)
  obtain ⟨N1, hN1⟩ := PlaqClus.clus_wT G h hh hN K hL0 P hP β hβ' c1 c2 c3 d1 d2 d3 ν hν h1 h2 h3 a Dd hDa (hdc a)
    (hdc (a + Dd)) mf κf u x y ms κs (ee k + 1) hmε hm1 hκ1 hκm hms hms0 hmsN hκs hu0 hu1 hx hy hsm hxy hD1 hD2 ε hε hε0
  have hct : ratPos.nn (ratR.mul c t0) := ratPos.nn_mul _ _ hc ht0
  have hct0 : ratR.mul c t0 ≠ ratR.zero := LibCRealOrd.mul_ne_zero' ratR ratPos ratOF hc0 ht00
  have hbP : ratPos.nn (ratR.mul β (LatBd.bA (K + 1))) := by
    have s := ExpProdTail.mul_le_l ratR ratO β hβ' (LatBd.bA_nn (K + 1))
    rw [show ratR.mul β ratR.zero = ratR.zero by generalize β = w; lib_ring] at s
    exact nn_of_eq (by unfold sub; lib_ring) s
  obtain ⟨N2, hN2⟩ := TruncErr.T_small (ratR.mul β (LatBd.bA (K + 1))) (ratR.mul c t0) hbP hct hct0 1
  obtain ⟨N3, hN3⟩ := TruncErr.T_small β (ratR.mul c t0) hβ hct hct0 P
  obtain ⟨N4, hN4⟩ := ZLowN.z_eventually G h hh hN (K + 1) hL0 P hP β hβ mf ms hmε hms hmsN c τc hτc hτc0 hcτ
  refine ⟨N1 + N2 + N3 + N4, fun j Nn eN => ?_⟩
  have hcl := hN1 (N2 + N3 + N4 + j)
  rw [show N1 + (N2 + N3 + N4 + j) = Nn by rw [eN]; lib_nat, eD] at hcl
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
  have ba := CSPlaq.bd_wT G h hh (K + 1) a c1 c2 c3 ν.idx d1 d2 d3 hN ha2 h1 h2 h3 k1 k2 k3 hν4
  have za := ZNAbs.zn_abs G h hh hN (K + 1) hL0 β hβ' Nn (mf Nn) (hmε Nn) hm0 _ ba
  have hsE := e_cube (ZNG G h (K + 1) β (mpC oneQ) Nn) E' hz0
  have hEq : ratO.le ratR.zero E' := nn_of_eq (by unfold sub; lib_ring) hE'
  have hEn : ratPos.nn (ratR.mul (ratR.mul (ratR.mul (ZNG G h (K + 1) β (mpC oneQ) Nn) (ZNG G h (K + 1) β (mpC oneQ) Nn)) (ZNG G h (K + 1) β (mpC oneQ) Nn)) E') := nn_of_eq (by first | (unfold sub; lib_ring) | lib_ring)
    (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ hz hz) hz) hEq)
  have hE0 : (ratR.mul (ratR.mul (ratR.mul (ZNG G h (K + 1) β (mpC oneQ) Nn) (ZNG G h (K + 1) β (mpC oneQ) Nn)) (ZNG G h (K + 1) β (mpC oneQ) Nn)) E') ≠ ratR.zero := LibCRealOrd.mul_ne_zero' ratR ratPos ratOF
    (LibCRealOrd.mul_ne_zero' ratR ratPos ratOF (LibCRealOrd.mul_ne_zero' ratR ratPos ratOF hz0 hz0) hz0) hE'0
  have hTE : ratO.le (Ecen K β Nn (ZNG G h (K + 1) β (mpC oneQ) Nn) (ratR.add (ZNG G h (K + 1) β (mpC oneQ) Nn) (ratR.add (ZNAbs.TT (K + 1) β Nn) (ZNAbs.TT (K + 1) β Nn)))) (ratR.mul (ratR.mul (ratR.mul (ZNG G h (K + 1) β (mpC oneQ) Nn) (ZNG G h (K + 1) β (mpC oneQ) Nn)) (ZNG G h (K + 1) β (mpC oneQ) Nn)) E') :=
    ecen_norm _ _ _ t0 E' hz ht0' hTT0 hTTz hTN' hEt
  have gcb : ∀ t, t < 2 * (K + 1) → ratO.le (ratR.mul (NormCen.i3 (ZNG G h (K + 1) β (mpC oneQ) Nn)) (Gc G h K β Nn c1 c2 c3 ν.idx d1 d2 d3 a t)) (ratR.add (ratR.add ratR.one η) (ratR.mul (ratR.add ratR.one η) (ratR.add ratR.one η))) := fun t ht =>
    gc_le G h hh hN K hL0 β hβ' Nn c1 c2 c3 ν.idx d1 d2 d3 h1 h2 h3 k1 k2 k3 hν4 a t ha2 ht (mf Nn) (hmε Nn) hm0
      t0 η hz hz0 hTTz h2t
  have hM1 : ratO.le ratR.one (ratR.add (ratR.add ratR.one η) (ratR.mul (ratR.add ratR.one η) (ratR.add ratR.one η))) := by
    have hη : ratO.le ratR.zero η := ratO.le_trans _ _ _ (TMZ.nn_add ratR ratO _ _ ht0' ht0') h2t
    exact RatioGap.le_of_sub ratR ratO _ _ (TMZ.nn_eq ratR ratO _ _ (by lib_ring)
      (TMZ.nn_add ratR ratO _ _ hη (ratO.mul_nonneg _ _ (TMZ.nn_add ratR ratO _ _ one_nn hη) (TMZ.nn_add ratR ratO _ _ one_nn hη))))
  have addE : ∀ t, t < 2 * (K + 1) → ratO.le (ratR.add (ratR.mul (NormCen.i3 (ZNG G h (K + 1) β (mpC oneQ) Nn)) (Gc G h K β Nn c1 c2 c3 ν.idx d1 d2 d3 a t)) (ratR.add (ratR.mul (NormCen.i3 (ZNG G h (K + 1) β (mpC oneQ) Nn)) (ratR.mul (ratR.mul (ratR.mul (ZNG G h (K + 1) β (mpC oneQ) Nn) (ZNG G h (K + 1) β (mpC oneQ) Nn)) (ZNG G h (K + 1) β (mpC oneQ) Nn)) E')) (ratR.mul (NormCen.i3 (ZNG G h (K + 1) β (mpC oneQ) Nn)) (ratR.mul (ratR.mul (ratR.mul (ZNG G h (K + 1) β (mpC oneQ) Nn) (ZNG G h (K + 1) β (mpC oneQ) Nn)) (ZNG G h (K + 1) β (mpC oneQ) Nn)) E'))))
      (ratR.add (ratR.add (ratR.add ratR.one η) (ratR.mul (ratR.add ratR.one η) (ratR.add ratR.one η))) (ratR.add E' E')) := fun t ht => by
    rw [hsE]
    exact ratO.add_le_add _ _ _ _ (gcb t ht) (ratO.le_refl _)
  have g := GapNormFix.gap_norm_fixed G h hh hgrp hOX hN hB K β hβ Nn c1 c2 c3 d1 d2 d3 ν hν h1 h2 h3 k1 k2 k3
    a b eab tm h0 k htm _ hz hz0 za.1 za.2 κs y u ε (ratO.le_trans _ _ _ (hκ1 0) (hκs 0)) hy hu0 hε
    (ratR.mul (ratR.mul (ratR.mul (ZNG G h (K + 1) β (mpC oneQ) Nn) (ZNG G h (K + 1) β (mpC oneQ) Nn)) (ZNG G h (K + 1) β (mpC oneQ) Nn)) E') (ratR.add (ratR.add ratR.one η) (ratR.mul (ratR.add ratR.one η) (ratR.add ratR.one η))) (ratR.add (ratR.add (ratR.add ratR.one η) (ratR.mul (ratR.add ratR.one η) (ratR.add ratR.one η))) (ratR.add E' E')) r e hEn hE0 hTE hM1
    (fun j hjk => gcb _ (htj j (Nat.le_of_lt hjk))) hj (addE b hb2) (fun j hjk => addE _ (htj j hjk))
    (by rw [hsE]; exact hδ1) hr hur he (by rw [hsE]; exact hεE) hcl hL (by rw [hsE]; exact hsmall)
  rw [hsE] at g
  exact ⟨hz0, g⟩

end

end GapNormN

#print axioms GapNormN.e_cube
#print axioms GapNormN.ecen_norm
#print axioms GapNormN.two_le
#print axioms GapNormN.gc_le
#print axioms GapNormN.gap_norm_eventually
