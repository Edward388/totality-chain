/-
  ym/FamLim — T45C-g5 step g5-8: the strong-coupling transfer-matrix gap for the truncation limit for the
  time-indexed family of a local observable F₀ (ym/FamObs.O: O t = S^t F₀ below the reflection plane,
  θ S^{2K+1−t} F₀ above it).  F₀ lives on a finite list of links (l₀ :: Lk₀) at times ≤ m (ym/LinkShift.LinkP) and
  |F₀| ≤ 1; the clustering constant of ym/ObsClus depends only on n = |l₀ :: Lk₀|, not on the box.  For a time step
  st, the chain b − st·2ʲ and clustering at distance st·2^{k+1} (u^st ≤ r²), under the strong-coupling hypotheses of
  ym/GapWilsonLimG and the length condition r B_c(n) ≤ 2^{k+1} e:
      ∃ E′ ∈ (0, 1],  RNonneg ( r (conn(O a, O b) + 2E′) + e − (conn(O a, O (b − st)) + 2E′) ),
  i.e. ⟨θF, T^st F⟩ ≤ r ⟨θF, F⟩ + e up to 2E′ in the limit N → ∞ (r ≈ ρ^st for u ≤ ρ²: the mass-gap form).  This is the plaquette
  gap ym/GapLimC.gap_lim with the plaquette replaced by an arbitrary local observable.
    BcL         the u-free clustering constant 4 (κ²)^{s_n} (1 + y)^{s_n}, s_n = (4n + 4n)·24
    bstarL_eq   BstarL n κ y u R = B_c(n) u^R
    bcL_nn      B_c(n) ≥ 0
    pw_addQ, pw_mulQ   x^{a+b} = x^a x^b, x^{mn} = (x^m)^n
    pw_mulR, hur_pow   (xy)ⁿ = xⁿyⁿ; u ≤ ρ² ⇒ u^st ≤ (ρ^st)², the hypothesis hur for r = ρ^st
    fam_hZ      Z_N(O t) = Z_N(O 0) below the plane (time translation invariance)
    fam_lim     the statement
  Lean 4 core only, no axioms.
-/
import ym.ObsLim
import ym.ObsClus
import ym.LinkMask
import ym.FamObs

namespace FamLim

open YMChain hiding Site sites up planes tsh
open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP CSPlaq
  CSGap LinkIntegral Indep GapWilson TorusDeg SiteSum ThetaDep LatVars LinkShift

/-- the u-free part of the clustering constant of a family of n links -/
def BcL (n : Nat) (κs y : Q) : Q :=
  ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one))
    (pwR ratR (ratR.mul κs κs) ((4 * n + 4 * n) * 24))) (pwR ratR (ratR.add ratR.one y) ((4 * n + 4 * n) * 24))

theorem bstarL_eq (n : Nat) (κs y u : Q) (R : Nat) :
    ObsClus.BstarL n κs y u R = ratR.mul (BcL n κs y) (pwR ratR u R) := by
  unfold ObsClus.BstarL BcL
  generalize pwR ratR (ratR.mul κs κs) ((4 * n + 4 * n) * 24) = A
  generalize pwR ratR (ratR.add ratR.one y) ((4 * n + 4 * n) * 24) = Y
  generalize pwR ratR u R = U
  lib_ring

theorem bcL_nn (n : Nat) (κs y : Q) (hκ0 : ratO.le ratR.zero κs) (hy : ratO.le ratR.zero y) :
    ratO.le ratR.zero (BcL n κs y) := by
  have h2 : ratO.le ratR.zero (ratR.add ratR.one ratR.one) := TMZ.nn_add ratR ratO _ _ one_nn one_nn
  exact ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ h2 h2)
      (GapWilsonLim.pw_nnG ratR ratO one_nn _ (ratO.mul_nonneg _ _ hκ0 hκ0) _))
    (GapWilsonLim.pw_nnG ratR ratO one_nn _ (TMZ.nn_add ratR ratO _ _ one_nn hy) _)

/-- x^{m n} = (x^m)^n -/
theorem pw_addQ (x : Q) (a : Nat) : ∀ b, pwR ratR x (a + b) = ratR.mul (pwR ratR x a) (pwR ratR x b)
  | 0 => by show pwR ratR x a = ratR.mul (pwR ratR x a) ratR.one; lib_ring
  | b + 1 => by
    show ratR.mul (pwR ratR x (a + b)) x = ratR.mul (pwR ratR x a) (ratR.mul (pwR ratR x b) x)
    rw [pw_addQ x a b]
    generalize pwR ratR x a = A
    generalize pwR ratR x b = B
    lib_ring

theorem pw_mulQ (x : Q) (m : Nat) : ∀ n, pwR ratR x (m * n) = pwR ratR (pwR ratR x m) n
  | 0 => rfl
  | n + 1 => by
    show pwR ratR x (m * n + m) = ratR.mul (pwR ratR (pwR ratR x m) n) (pwR ratR x m)
    rw [pw_addQ x (m * n) m, pw_mulQ x m n]

theorem pw_mulR (x y : Q) : ∀ n, pwR ratR (ratR.mul x y) n = ratR.mul (pwR ratR x n) (pwR ratR y n)
  | 0 => by show ratR.one = ratR.mul ratR.one ratR.one; lib_ring
  | n + 1 => by
    show ratR.mul (pwR ratR (ratR.mul x y) n) (ratR.mul x y) =
      ratR.mul (ratR.mul (pwR ratR x n) x) (ratR.mul (pwR ratR y n) y)
    rw [pw_mulR x y n]
    generalize pwR ratR x n = A
    generalize pwR ratR y n = B
    lib_ring

/-- u ≤ ρ² ⇒ u^st ≤ ρ^st ρ^st: the hypothesis hur of fam_lim for r = ρ^st -/
theorem hur_pow (u ρ : Q) (hu0 : ratO.le ratR.zero u) (hu : ratO.le u (ratR.mul ρ ρ)) (st : Nat) :
    ratO.le (pwR ratR u st) (ratR.mul (pwR ratR ρ st) (pwR ratR ρ st)) := by
  have m := GapWilsonLim.pw_mono' ratR ratO one_nn u (ratR.mul ρ ρ) hu0 hu st
  rw [pw_mulR] at m
  exact m

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
/-- Z_N(O t) = Z_N(O 0) below the plane -/
theorem fam_hZ (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (K : Nat) (β : Q) (F0 : MP) (N t : Nat)
    (ht : t < K + 1) : ZNG G h (K + 1) β (FamObs.O G.N K F0 t) N = ZNG G h (K + 1) β (FamObs.O G.N K F0 0) N := by
  rw [FamObs.O_lo G.N K F0 t ht, FamObs.O_lo G.N K F0 0 (Nat.succ_pos K)]
  exact FamObs.zsPow G h hh hgrp hOX K β F0 N t

include hh in
/-- **the transfer-matrix gap of the family of a local observable, for the truncation limit** -/
theorem fam_lim (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (hN : 0 < G.N)
    (hB : 0 < 2 * G.N * G.N) (K : Nat) (hL0 : 0 < nLinks (K + 1)) (P : Nat) (hP' : (WilsonMatch.plaqL (K + 1)).length = P + 1)
    (β : Q) (hβ : ratPos.nn β)
    (F0 : MP) (l0 : Lnk) (Lk0 : List Lnk) (m : Nat)
    (hT : ∀ l, memL l (l0 :: Lk0) → l.1 ≤ m)
    (hC : ∀ l, memL l (l0 :: Lk0) → l.2.1 < 2 * (K + 1) ∧ l.2.2.1 < 2 * (K + 1) ∧ l.2.2.2.1 < 2 * (K + 1))
    (hF0 : ThetaDep.VarsIn (LinkP G.N (K + 1) (shP (fun x => memL x (l0 :: Lk0)) 0)) F0)
    (hF0b : BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks (K + 1))) ratR.one F0)
    (a b : Nat) (eab : a + b + 1 = 2 * K + 2) (tm : Nat → Nat) (st : Nat) (h0 : tm 0 + st = b)
    (k : Nat) (htm : ∀ j, j < k + 1 → tm (j + 1) + st * (ee j + 1) = tm j)
    (a' Dd : Nat) (ham : a + m < K + 1) (ha' : 0 < a') (ham' : a' + m < K + 1)
    (et : a' + tm (k + 1) + 1 = 2 * K + 2) (elo : a + Dd + m + a' + 1 = 2 * (K + 1))
    (hD1 : 2 * (st * (ee k + 1)) + 2 + (m + 1) < Dd) (hD2 : Dd + (m + 1) + (2 * (st * (ee k + 1)) + 2) < 2 * (K + 1))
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
    (r e : Q) (hr : ratO.le ratR.zero r) (hur : ratO.le (pwR ratR u st) (ratR.mul r r)) (he : ratO.le ratR.zero e) (he0 : e ≠ ratR.zero)
    (he1 : ratO.le e ratR.one)
    (hLg : ratO.le (ratR.mul r (BcL (l0 :: Lk0).length κs y)) (ratR.mul (natR ratR (ee k + ee k + 2)) e))
    (hj : ∀ j, j < k + 1 → a + st * (ee j + 1) + st * (ee j + 1) + (m + 1) < K + 1) :
    ∃ E', ratPos.nn E' ∧ E' ≠ ratR.zero ∧ ratO.le E' ratR.one ∧
    RNonneg (fun N => ratR.add (ratR.add (ratR.mul r (ratR.add
        (GapRnn.conn G h (K + 1) β (FamObs.O G.N K F0 a) (FamObs.O G.N K F0 b) N) (ratR.add E' E'))) e)
      (ratR.neg (ratR.add (GapRnn.conn G h (K + 1) β (FamObs.O G.N K F0 a) (FamObs.O G.N K F0 (tm 0)) N)
        (ratR.add E' E')))) := by
  have hβ' : ratO.le ratR.zero β := nn_of_eq (by unfold sub; lib_ring) hβ
  have hF : VarsIn (ThetaShiftP.LowV G.N (K + 1) m) F0 := LinkMask.low_of_link G.N (K + 1) m (l0 :: Lk0) hT F0 hF0
  have hκ0 : ratO.le ratR.zero κs := ratO.le_trans _ _ _ one_nn (ratO.le_trans _ _ _ (hκ1 0) (hκs 0))
  refine ObsLim.gap_limO G h hh hgrp hOX hN hB K hL0 P hP' β hβ (FamObs.O G.N K F0) (m + 1)
    (fun t ht => FamObs.fam_hV G.N K m F0 hF t ht)
    (fun a b ha e => FamObs.fam_hθ G.N K m F0 a b ha e)
    (fun t _ => CertSubL.bd_O G h hh hgrp hOX hN K F0 hF0b t)
    (fun N a1 a2 b1 b2 k hk ha2 e1 e2 => FamObs.fam_hsym G h hh hgrp hOX K β N m F0 hF a1 a2 b1 b2 k hk ha2 e1 e2)
    (fun N s k j i hs hj e => FamObs.fam_hsh G h hh hgrp hOX K β N m F0 hF s k j i hs hj e)
    (fun N t ht => fam_hZ G h hh hgrp hOX K β F0 N t (Nat.lt_of_le_of_lt (Nat.le_add_right t (m + 1)) ht))
    a b eab tm st h0 k htm mf ms hmε hms hmsN (BcL (l0 :: Lk0).length κs y) (pwR ratR u st) (bcL_nn _ κs y hκ0 hy)
    (GapWilsonLim.pw_nnG ratR ratO one_nn u hu0 st)
    (fun ε hε hε0 => ?_) c τc hc' hc0 hτc hτc0 hcτ r e hr hur he he0 he1 hLg hj
  obtain ⟨N1, hN1⟩ := ObsClus.clus_O G h hh hgrp hOX hN K hL0 P hP' β hβ' F0 l0 Lk0 m hT hC hF0 hF0b
    a a' (tm (k + 1)) Dd (st * (ee k + 1)) ham ha' ham' et elo hD1 hD2 mf κf u x y ms κs hmε hm1 hκ1 hκm hms hms0 hmsN hκs
    hu0 hu1 hx hy hsm hxy ε hε hε0
  refine ⟨N1, fun j => ?_⟩
  have t := hN1 j
  rw [bstarL_eq, pw_mulQ] at t
  exact t

end

end FamLim

#print axioms FamLim.bstarL_eq
#print axioms FamLim.bcL_nn
#print axioms FamLim.pw_addQ
#print axioms FamLim.pw_mulQ
#print axioms FamLim.pw_mulR
#print axioms FamLim.hur_pow
#print axioms FamLim.fam_hZ
#print axioms FamLim.fam_lim
