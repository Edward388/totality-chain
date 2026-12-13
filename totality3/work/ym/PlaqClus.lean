/-
  ym/PlaqClus — T45C-g5 step 6d(ii): the strong-coupling clustering bound of GapWilsonLim.gap_wilson_lim for the
  scaled time-like plaquettes w_t of ym/CSPlaq, with a constant that does not depend on the pair.  For lower time a,
  upper time a + D with 2R + 2 < D and D + 2R + 2 < 2H (far in both directions of the time circle), and every ε > 0:
      ∃ N0, ∀ j,  |2 (Z(w_a w_{a+D}) Z(1) − Z(w_a) Z(w_{a+D}))| ≤ (B* + ε) Z(1)²      (Z = Z_{N0+j}),
  with B* = 4 (κ²)^{192} (1 + y)^{192} u^R.  Ingredients: ym/PlaqBridge (w_t is the plaquette code wq),
  ym/MemSite (the plaquettes are in PL), ym/TimeFar (they are far on the torus), ym/STouch (the exponent s ≤ 192)
  and ym/PwExp (monotonicity in the exponent).
    Bstar      the uniform constant B*
    bs_mono    (B + ε) z² ≤ (B* + ε) z² from the factorwise bounds
    clus_wT    the clustering bound above
    gam_bound  the centred correlation Γ = z (z c − m m′) of ym/CSCen: 2Γ ≤ p_z · e p_z² when
               abs(2 (c z − m m′)) ≤ e z² and z = ±p_z
  Lean 4 core only, no axioms.
-/
import ym.GapWilsonLim
import ym.PlaqBridge
import ym.MemSite
import ym.TimeFar
import ym.STouch
import ym.PwExp
import ym.CSCen

namespace PlaqClus

open YMChain hiding Site sites up planes tsh
open Closure Factor Degree LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
  HaarGenP GapWilson TorusFar TorusDeg SiteSum CSPlaq PlaqShift

/-- the uniform clustering constant 4 (κ²)^{192} ((1 + y)^{192} u^R) -/
def Bstar (κs y u : Q) (Rr : Nat) : Q :=
  ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one))
    (LinkIntegral.pwR ratR (ratR.mul κs κs) (8 * 24)))
    (ratR.mul (LinkIntegral.pwR ratR (ratR.add ratR.one y) (8 * 24)) (LinkIntegral.pwR ratR u Rr))

/-- the factorwise comparison of the two constants (pure algebra) -/
theorem bs_mono (A A' B B' U zz ε : Q) (hA : ratO.le ratR.zero A) (hAA : ratO.le A A') (hB : ratO.le ratR.zero B)
    (hBB : ratO.le B B') (hU : ratO.le ratR.zero U) (hzz : ratO.le ratR.zero zz) :
    ratO.le ratR.zero
      (ratR.add (ratR.mul (ratR.add (ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) A')
          (ratR.mul B' U)) ε) zz)
        (ratR.neg (ratR.mul (ratR.add (ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) A)
          (ratR.mul B U)) ε) zz))) := by
  have h2 : ratO.le ratR.zero (ratR.add ratR.one ratR.one) := TMZ.nn_add ratR ratO _ _ one_nn one_nn
  have h4 := ratO.mul_nonneg _ _ h2 h2
  have hB' : ratO.le ratR.zero B' := ratO.le_trans _ _ _ hB hBB
  have d := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ h4 hU)
    (TMZ.nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ (TMZ.nn_sub_of_le ratR ratO _ _ hAA) hB')
      (ratO.mul_nonneg _ _ hA (TMZ.nn_sub_of_le ratR ratO _ _ hBB)))) hzz
  refine TMZ.nn_eq ratR ratO _ _ ?_ d
  lib_ring

/-- **the centred correlation from the clustering bound**: Γ + Γ ≤ p_z (e p_z²) -/
theorem gam_bound (z pz c m m' e : Q) (hpz : ratO.le ratR.zero pz) (ez : z = pz ∨ z = ratR.neg pz)
    (hc : TMZ.AbsLe ratR ratO (ratR.mul e (ratR.mul z z))
      (ratR.add (ratR.add (ratR.mul c z) (ratR.neg (ratR.mul m m'))) (ratR.add (ratR.mul c z) (ratR.neg (ratR.mul m m'))))) :
    ratO.le (ratR.add (CSCen.gam z m m' c) (CSCen.gam z m m' c)) (ratR.mul pz (ratR.mul e (ratR.mul pz pz))) := by
  unfold CSCen.gam
  cases ez with
  | inl e1 =>
    rw [e1] at hc ⊢
    exact RatioGap.le_of_sub ratR ratO _ _ (TMZ.nn_eq ratR ratO _ _ (by lib_ring) (ratO.mul_nonneg _ _ hpz hc.2))
  | inr e1 =>
    rw [e1] at hc ⊢
    exact RatioGap.le_of_sub ratR ratO _ _ (TMZ.nn_eq ratR ratO _ _ (by lib_ring) (ratO.mul_nonneg _ _ hpz hc.1))

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
/-- **clustering of the scaled plaquettes with a uniform constant** -/
theorem clus_wT (hN : 0 < G.N) (K : Nat) (hL : 0 < nLinks (K + 1)) (P : Nat) (hP : (WilsonMatch.plaqL (K + 1)).length = P + 1)
    (β : Q) (hβ : ratO.le ratR.zero β) (c1 c2 c3 d1 d2 d3 : Nat) (ν : Dir) (hν : ν ≠ Dir.d0)
    (h1 : c1 < 2 * (K + 1)) (h2 : c2 < 2 * (K + 1)) (h3 : c3 < 2 * (K + 1))
    (a D : Nat) (ha : a + D < 2 * (K + 1))
    (hda : (site (K + 1) a c1 c2 c3).sh (K + 1) ν = site (K + 1) a d1 d2 d3)
    (hdt : (site (K + 1) (a + D) c1 c2 c3).sh (K + 1) ν = site (K + 1) (a + D) d1 d2 d3)
    (mf κf : Nat → Q) (u x y ms κs : Q) (Rr : Nat)
    (hmε : ∀ N, ratR.add (mf N) (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1)) = ratR.one)
    (hm1 : ∀ N, ratO.le (mf N) ratR.one) (hκ1 : ∀ N, ratO.le ratR.one (κf N)) (hκm : ∀ N, ratR.mul (κf N) (mf N) = ratR.one)
    (hms : ratO.le ratR.zero ms) (hms0 : ms ≠ ratR.zero) (hmsN : ∀ N, ratO.le ms (mf N)) (hκs : ∀ N, ratO.le (κf N) κs)
    (hu0 : ratO.le ratR.zero u) (hu1 : ratO.le u ratR.one) (hx : ratO.le ratR.zero x) (hy : ratO.le ratR.zero y)
    (hsmall : ∀ N, ratO.le (ratR.mul (ratR.add (ratR.add (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1))
        (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1))) (ratR.mul (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1))
        (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1)))) (LinkIntegral.pwR ratR (ratR.mul (κf N) (κf N)) (4 * 24 + 1))) (ratR.mul u x))
    (hxy : ratO.le (ratR.mul x (LinkIntegral.pwR ratR (ratR.add ratR.one y) (4 * 24))) y)
    (hD1 : 2 * Rr + 2 < D) (hD2 : D + (2 * Rr + 2) < 2 * (K + 1))
    (ε : Q) (hε : ratO.le ratR.zero ε) (hε0 : ε ≠ ratR.zero) :
    ∃ N0, ∀ j, TMZ.AbsLe ratR ratO
      (ratR.mul (ratR.add (Bstar κs y u Rr) ε)
        (ratR.mul (ZNG G h (K + 1) β (mpC ratR.one) (N0 + j)) (ZNG G h (K + 1) β (mpC ratR.one) (N0 + j))))
      (ratR.add
        (ratR.add (ratR.mul (ZNG G h (K + 1) β (mpMul (wT G.N (K + 1) a c1 c2 c3 ν.idx d1 d2 d3)
            (wT G.N (K + 1) (a + D) c1 c2 c3 ν.idx d1 d2 d3)) (N0 + j)) (ZNG G h (K + 1) β (mpC ratR.one) (N0 + j)))
          (ratR.neg (ratR.mul (ZNG G h (K + 1) β (wT G.N (K + 1) a c1 c2 c3 ν.idx d1 d2 d3) (N0 + j))
            (ZNG G h (K + 1) β (wT G.N (K + 1) (a + D) c1 c2 c3 ν.idx d1 d2 d3) (N0 + j)))))
        (ratR.add (ratR.mul (ZNG G h (K + 1) β (mpMul (wT G.N (K + 1) a c1 c2 c3 ν.idx d1 d2 d3)
            (wT G.N (K + 1) (a + D) c1 c2 c3 ν.idx d1 d2 d3)) (N0 + j)) (ZNG G h (K + 1) β (mpC ratR.one) (N0 + j)))
          (ratR.neg (ratR.mul (ZNG G h (K + 1) β (wT G.N (K + 1) a c1 c2 c3 ν.idx d1 d2 d3) (N0 + j))
            (ZNG G h (K + 1) β (wT G.N (K + 1) (a + D) c1 c2 c3 ν.idx d1 d2 d3) (N0 + j)))))) := by
  have ha0 : a < 2 * (K + 1) := Nat.lt_of_le_of_lt (Nat.le_add_right a D) ha
  have hp0 := MemSite.mem_PL_site (K + 1) a c1 c2 c3 ν hν ha0 h1 h2 h3
  have hq0 := MemSite.mem_PL_site (K + 1) (a + D) c1 c2 c3 ν hν ha h1 h2 h3
  have hfar := TimeFar.time_far_site (K + 1) (2 * Rr + 2) a D c1 c2 c3 c1 c2 c3 hD1 hD2
  have g := GapWilsonLim.gap_wilson_lim G h hh hN (K + 1) hL P hP β hβ
    (site (K + 1) a c1 c2 c3, (Dir.d0, ν)) (site (K + 1) (a + D) c1 c2 c3, (Dir.d0, ν)) hp0 hq0
    mf κf u x y ms κs Rr hmε hm1 hκ1 hκm hms hms0 hmsN hκs hu0 hu1 hx hy hsmall hxy hfar ε hε hε0
  obtain ⟨N0, hN0⟩ := g
  have pa : PEq (wT G.N (K + 1) a c1 c2 c3 ν.idx d1 d2 d3)
      (wq G.N (quadOf (K + 1) (site (K + 1) a c1 c2 c3, (Dir.d0, ν)))) :=
    fun ρ => PlaqBridge.ev_wT G.N hN (K + 1) a c1 c2 c3 d1 d2 d3 ν hda ρ
  have pt : PEq (wT G.N (K + 1) (a + D) c1 c2 c3 ν.idx d1 d2 d3)
      (wq G.N (quadOf (K + 1) (site (K + 1) (a + D) c1 c2 c3, (Dir.d0, ν)))) :=
    fun ρ => PlaqBridge.ev_wT G.N hN (K + 1) (a + D) c1 c2 c3 d1 d2 d3 ν hdt ρ
  have hs := STouch.s_bound (K + 1) (site (K + 1) a c1 c2 c3, (Dir.d0, ν)) (site (K + 1) (a + D) c1 c2 c3, (Dir.d0, ν))
  have hκ : ratO.le ratR.one κs := ratO.le_trans _ _ _ (hκ1 0) (hκs 0)
  have hκ0 : ratO.le ratR.zero κs := ratO.le_trans _ _ _ one_nn hκ
  have hκ2 : ratO.le ratR.one (ratR.mul κs κs) :=
    RatioGap.le_of_sub ratR ratO _ _ (TMZ.nn_eq ratR ratO _ _ (by lib_ring)
      (TMZ.nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ (TMZ.nn_sub_of_le ratR ratO _ _ hκ) hκ0)
        (TMZ.nn_sub_of_le ratR ratO _ _ hκ)))
  have hy1 : ratO.le ratR.one (ratR.add ratR.one y) :=
    RatioGap.le_of_sub ratR ratO _ _ (TMZ.nn_eq ratR ratO _ _ (by lib_ring) hy)
  refine ⟨N0, fun j => ?_⟩
  have b := hN0 j
  refine CombineGap.abs_eq ratR ratO _ _ _ _ rfl ?_ (TMZ.abs_mono ratR ratO _ _ _ b ?_)
  · rw [zng_peq G h hh _ β _ _ (peq_mul _ _ _ _ pa pt) (N0 + j), zng_peq G h hh _ β _ _ pa (N0 + j),
      zng_peq G h hh _ β _ _ pt (N0 + j)]
  · unfold Bstar
    generalize cnt ((PV (K + 1)).map (fun r => touch r (GKS.zadd
      (vecT (nLinks (K + 1)) (quadOf (K + 1) (site (K + 1) a c1 c2 c3, (Dir.d0, ν))))
      (vecT (nLinks (K + 1)) (quadOf (K + 1) (site (K + 1) (a + D) c1 c2 c3, (Dir.d0, ν))))))) = s at hs ⊢
    exact bs_mono _ _ _ _ _ _ ε
      (GapWilsonLim.pw_nnG ratR ratO one_nn _ (ratO.le_trans _ _ _ one_nn hκ2) s)
      (PwExp.pw_exp_mono ratR ratO one_nn _ hκ2 s (8 * 24) hs)
      (GapWilsonLim.pw_nnG ratR ratO one_nn _ (ratO.le_trans _ _ _ one_nn hy1) s)
      (PwExp.pw_exp_mono ratR ratO one_nn _ hy1 s (8 * 24) hs)
      (GapWilsonLim.pw_nnG ratR ratO one_nn u hu0 Rr)
      (HaarGenS.sq_nn _)

end

end PlaqClus

#print axioms PlaqClus.bs_mono
#print axioms PlaqClus.clus_wT
#print axioms PlaqClus.gam_bound
