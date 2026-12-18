/-
  ym/GapClose — T45C-g5 step 8: the normalised strong-coupling gap of ym/GapNormN with all auxiliary constants
  chosen.  Given the target gap factor r and additive error 0 < e ≤ 1 (with the clustering margin
  r B_c ≤ 2^{k+1} e), there is a rational 0 < E′ ≤ 1 such that at all large truncation orders N
      g_a(b − 1) + 2E′ ≤ r (g_a(b) + 2E′) + e,     g = Γ/Z_N(1)³ (normalised centred plaquette correlation),
  i.e. ⟨θF, T F⟩ ≤ r ⟨θF, F⟩ + e for the centred plaquette vector up to 2E′.  The choices: η = 1 (M = 6),
  E′ = P/(L + P + 1) with P = e^{2^{k+1}} (ym/GapPick; gives dE ≤ 1 and the smallness of ym/GapSmall),
  t₀ from ym/GapT0, the clustering tolerance ε = E′.
    pw_ne, pw_le_one   eⁿ ≠ 0 and eⁿ ≤ 1 for 0 < e ≤ 1
    gap_close          the gap with chosen constants
  Lean 4 core only, no axioms.
-/
import ym.GapNormN
import ym.GapT0

namespace GapClose

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP CSPlaq
  CSGap LinkIntegral Indep CSCenD GapWilson TorusDeg SiteSum GapNormN

/-- M = (1 + η) + (1 + η)² at η = 1 -/
def M6 : Q := (ratR.add (ratR.add ratR.one ratR.one) (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)))

/-- B bound M + 2 -/
def M8 : Q := ratR.add M6 (ratR.add ratR.one ratR.one)

/-- W_{k+1}(M + 2) + (M + 2)^{2^{k+1}} -/
def X0 (k : Nat) : Q := ratR.add (CSErr.wErr ratR M8 (k + 1)) (pwR ratR M8 (ee (k + 1)))

/-- the E-linear coefficient (M + 1)(8 X0 + 4) -/
def Lc (k : Nat) : Q := ratR.mul (ratR.add M6 ratR.one) (ratR.add (ratR.mul (X0 k) (ratR.add (ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) (ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)))) (ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)))

theorem pw_ne (e : Q) (he0 : e ≠ ratR.zero) : ∀ n, pwR ratR e n ≠ ratR.zero
  | 0 => LibRat.one_ne_zero
  | n + 1 => LibCRealOrd.mul_ne_zero' ratR ratPos ratOF (pw_ne e he0 n) he0

theorem pw_le_one (e : Q) (he : ratO.le ratR.zero e) (he1 : ratO.le e ratR.one) : ∀ n, ratO.le (pwR ratR e n) ratR.one
  | 0 => ratO.le_refl _
  | n + 1 => by
    have t := GapSmall.mul_mono _ _ _ _ (GapIterR.pw_nn e he n) (pw_le_one e he he1 n) he he1
    have q : ratR.mul ratR.one ratR.one = ratR.one := by lib_ring
    rw [q] at t
    exact t

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
/-- **the normalised strong-coupling gap with all auxiliary constants chosen** -/
theorem gap_close (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (hN : 0 < G.N)
    (hB : 0 < 2 * G.N * G.N) (K : Nat) (hL0 : 0 < nLinks (K + 1)) (P : Nat) (hP' : (WilsonMatch.plaqL (K + 1)).length = P + 1)
    (β : Q) (hβ : ratPos.nn β) (c1 c2 c3 d1 d2 d3 : Nat) (ν : Dir) (hν : ν ≠ Dir.d0)
    (h1 : c1 < 2 * (K + 1)) (h2' : c2 < 2 * (K + 1)) (h3 : c3 < 2 * (K + 1)) (k1 : d1 < 2 * (K + 1))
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
    (c τc : Q) (hc' : ratPos.nn c) (hc0 : c ≠ ratR.zero) (hτc : ratPos.nn τc) (hτc0 : τc ≠ ratR.zero)
    (hcτ : ratO.le (ratR.add c τc) (LinkIntegral.pwR ratR ms (WilsonMatch.plaqL (K + 1)).length))
    (r e : Q) (hr : ratO.le ratR.zero r) (hur : ratO.le u (ratR.mul r r)) (he : ratO.le ratR.zero e) (he0 : e ≠ ratR.zero) (he1 : ratO.le e ratR.one)
    (hLg : ratO.le (ratR.mul r (GapFix.Bc κs y)) (ratR.mul (natR ratR (ee k + ee k + 2)) e))
    (hj : ∀ j, j < k + 1 → a + (ee j + 1) < K + 1) :
    ∃ E', ratPos.nn E' ∧ E' ≠ ratR.zero ∧ ratO.le E' ratR.one ∧ ∃ N0, ∀ j, ∀ Nn, Nn = N0 + j →
    ZNG G h (K + 1) β (mpC oneQ) Nn ≠ ratR.zero ∧
    ratO.le (ratR.add (ratR.mul (NormCen.i3 (ZNG G h (K + 1) β (mpC oneQ) Nn)) (Gc G h K β Nn c1 c2 c3 ν.idx d1 d2 d3 a (tm 0))) (ratR.add E' E'))
      (ratR.add (ratR.mul r (ratR.add (ratR.mul (NormCen.i3 (ZNG G h (K + 1) β (mpC oneQ) Nn)) (Gc G h K β Nn c1 c2 c3 ν.idx d1 d2 d3 a b)) (ratR.add E' E'))) e) := by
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
    generalize (X0 k) = w
    lib_ring
  have hc := ratO.le_trans _ _ _ hcL hLE
  have hdL : ratO.le (ratR.mul (ratR.add (ratR.add E E) (ratR.add E E)) (ratR.add M6 ratR.one)) (ratR.mul (Lc k) E) := by
    have hw : ratO.le ratR.zero (ratR.mul (ratR.mul (ratR.mul (ratR.add M6 ratR.one) (X0 k)) (ratR.add (ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) (ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)))) E) :=
      ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (TMZ.nn_add ratR ratO _ _ hM one_nn) hX0)
        (TMZ.nn_add ratR ratO _ _ h4 h4)) hE
    refine RatioGap.le_of_sub ratR ratO _ _ (TMZ.nn_eq ratR ratO _ _ ?_ hw)
    unfold Lc
    generalize (X0 k) = w
    lib_ring
  have hδ1 : ratO.le (CSGapN.dE E M6) ratR.one :=
    ratO.le_trans _ _ _ (GapSmall.dE_le E M6 hE hE1)
      (ratO.le_trans _ _ _ hdL (ratO.le_trans _ _ _ hLE hP1))
  have hsmall := GapSmall.gap_small M6 E (pwR ratR e (ee k + ee k + 2)) (k + 1) (ee (k + 1)) hM hE hE1 hP hP0 hc
  refine ⟨E, hEn, hE0, hE1, ?_⟩
  exact gap_norm_eventually G h hh hgrp hOX hN hB K hL0 P hP' β hβ c1 c2 c3 d1 d2 d3 ν hν h1 h2' h3 k1 k2 k3 hdc
    a b eab tm h0 k Dd htm eD hD1 hD2 mf κf u x y ms κs hmε hm1 hκ1 hκm hms hms0 hmsN hκs hu0 hu1 hx hy hsm hxy
    c τc hc' hc0 hτc hτc0 hcτ t0 ratR.one E E r e ht0 ht00 h2t hEn hE0 hEt hE hE0 (ratO.le_refl E)
    hr hur he hLg hj hδ1 hsmall

end

end GapClose

#print axioms GapClose.pw_ne
#print axioms GapClose.pw_le_one
#print axioms GapClose.gap_close
