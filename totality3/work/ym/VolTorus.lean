/-
  ym/VolTorus — T45C-g5 step g5-9c, fourth piece: one volume step in the periodic box.  On the box of half size H₀ take
  the truncated Wilson weights w_i = 1 + Σ_{1≤k≤N} c_k β^k w_p^k of the plaquettes in a mask M.  Switching on one more
  plaquette y changes the normalised expectation of an observable Up (|Up| ≤ 1, supported on the links of p) by at
  most (B/2) κ, B = (2K₁)² (κ²)^s (1 + y)^s u^R, K₁ = 1 + Σ a_k, if the touch ball of radius R around p misses y.
  This is ym/GapVolE.vol_step_E with the plaquette list of the torus (degree 24, ym/TorusDeg) and the certificates of
  ym/GapWilson; it holds for every gauge group, every mask, every truncation order N, with constants that do not
  depend on the box.  It compares the full box with the box in which only a ball around the observable is kept.
    dep_wC      the weight 1 + f depends on the links of f
    dep_wT      the weight of plaquette i depends on the links of plaquette i
    bd_up       |Up| ≤ 1 ⇒ |Up| ≤ K₁
    vol_step_T  **the volume step**
  Lean 4 core only, no axioms.
-/
import ym.WSplit
import ym.GapVolE
import ym.WilsonZdE
import ym.GapWilsonG

namespace VolTorus

open YMChain hiding Site sites up planes tsh
open Closure Factor Seeds Degree Reach Indep Poly HaarE HaarPolyE DupAlgHE LibRat
  Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing TorusIdx TorusSh TorusSites TorusDeg TorusFar WilsonMatch
  GapWilson

section gen
variable {R : Type} (K : DetChain.CRing R) (O : ORing K) {G : Type} {L : Nat} (H : HaarE K O G L)

theorem dep_wC (f : Nat → H.A) (c0 : R) (i : Nat) (S : List Bool) (hf : depOn S (H.ev (f i))) :
    depOn S (H.ev (wC K O H f c0 i)) := fun c c' ag => by
  show H.ev (H.add (H.const c0) (f i)) c = H.ev (H.add (H.const c0) (f i)) c'
  rw [H.ev_add, H.ev_add, H.ev_const, H.ev_const, hf c c' ag]

/-- a certified bound may be enlarged -/
theorem bd_up (A B : R) (hAB : O.le K.zero (K.add B (K.neg A))) (x : H.A) (hx : BoundE.Bd K O H A x) :
    BoundE.Bd K O H B x := by
  constructor
  · refine H.cert_ext _ _ (fun c => ?_) (H.cert_add _ _ (H.cert_const _ hAB) hx.1)
    ev_norm
    generalize H.ev x c = z
    lib_ring
  · refine H.cert_ext _ _ (fun c => ?_) (H.cert_add _ _ (H.cert_const _ hAB) hx.2)
    ev_norm
    generalize H.ev x c = z
    lib_ring

end gen

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
/-- the truncated weight of plaquette i depends only on its four links -/
theorem dep_wT (H0 : Nat) (a : Nat → Q) (n i : Nat) (hi : i < (PV H0).length) :
    depOn ((nthL (PV H0) i).map nzb) ((HaarGenE.haarGen G h hh (nLinks H0)).ev
      (wC ratR ratO (HaarGenE.haarGen G h hh (nLinks H0))
        (fun j => PowCertE.sumC ratR ratO (HaarGenE.haarGen G h hh (nLinks H0)) a (wpF G H0 j) n) ratR.one i)) := by
  refine dep_wC ratR ratO (HaarGenE.haarGen G h hh (nLinks H0)) _ ratR.one i _ ?_
  have d := dep_weights G h hh H0 a n i
  have hl : (nthL (PV H0) i).length = nLinks H0 := by
    rw [PV_len] at hi
    show (nthL ((plaqL H0).map (vecT (nLinks H0))) i).length = _
    rw [nthL_mapQ _ _ i hi]
    exact vecT_len _ _
  have e : spP (nLinks H0) (PV H0) i = (nthL (PV H0) i).map nzb := padB_id _ _ ((len_map' _ _).trans hl)
  rw [e] at d
  exact d

include hh in
set_option maxHeartbeats 2000000 in
/-- **one volume step in the periodic box** -/
theorem vol_step_T (hN : 0 < G.N) (H0 : Nat) (β : Q) (hβ : ratO.le ratR.zero β) (N : Nat)
    (p : List Nat) (hpL : p.length = nLinks H0) (yi : Nat) (hyP : yi < (PV H0).length) (hpq : disjN p (nthL (PV H0) yi))
    (Up : MP) (bp : BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks H0)) ratR.one Up)
    (hUp : depOn (p.map nzb) ((HaarGenE.haarGen G h hh (nLinks H0)).ev Up))
    (m κ u x y : Q) (Rr : Nat)
    (hmε : ratR.add m (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1)) = ratR.one)
    (hm : ratO.le ratR.zero m) (hmne : m ≠ ratR.zero) (hm1 : ratO.le m ratR.one)
    (hκ1 : ratO.le ratR.one κ) (hκm : ratR.mul κ m = ratR.one)
    (hu0 : ratO.le ratR.zero u) (hu1 : ratO.le u ratR.one) (hx : ratO.le ratR.zero x) (hy : ratO.le ratR.zero y)
    (hsmall : ratO.le (ratR.mul (ratR.add (ratR.add (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1))
        (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1))) (ratR.mul (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1))
        (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1)))) (LinkIntegral.pwR ratR (ratR.mul κ κ) (4 * 24 + 1))) (ratR.mul u x))
    (hxy : ratO.le (ratR.mul x (LinkIntegral.pwR ratR (ratR.add ratR.one y) (4 * 24))) y)
    (hfar : ∀ i, i < (PV H0).length → nthB (ball (fun r => touch r p) (PV H0) Rr) i = true →
      touch (nthL (PV H0) i) (nthL (PV H0) yi) = false)
    (M : List Bool) (hM : M.length = (PV H0).length) (hMy : nthB M yi = false) :
    let HW := HaarGenE.haarGen G h hh (nLinks H0)
    let w : Nat → HW.A := wC ratR ratO HW
      (fun i => PowCertE.sumC ratR ratO HW (ProdBridgeE.aT ratR ExpRat.cfQ β) (wpF G H0 i) (N + 1)) ratR.one
    let K1 := ratR.add ratR.one (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1))
    let s := cnt ((PV H0).map (fun r => touch r (GKS.zadd p (nthL (PV H0) yi))))
    let B := ratR.mul (ratR.mul (ratR.mul (ratR.add K1 K1) (ratR.add K1 K1)) (LinkIntegral.pwR ratR (ratR.mul κ κ) s))
      (ratR.mul (LinkIntegral.pwR ratR (ratR.add ratR.one y) s) (LinkIntegral.pwR ratR u Rr))
    let Z := ZxE ratR ratO HW w M (HW.const ratR.one)
    let Z' := ZxE ratR ratO HW w (Seeds.upd M yi true) (HW.const ratR.one)
    let D := ratR.add (OField.E ratR ratO WilsonZdE.ratF (ZxE ratR ratO HW w (Seeds.upd M yi true) Up) Z')
      (ratR.neg (OField.E ratR ratO WilsonZdE.ratF (ZxE ratR ratO HW w M Up) Z))
    ratO.le (ratR.neg (ratR.mul (ratR.mul WSplit.hq B) κ)) D ∧ ratO.le D (ratR.mul (ratR.mul WSplit.hq B) κ) := by
  intro HW w K1 s B Z Z' D
  have hdegT := deg_T H0 (nLinks H0)
  rw [← PV_eq] at hdegT
  have hlen : ∀ i, i < (PV H0).length → (nthL (PV H0) i).length = nLinks H0 := fun i hi => by
    rw [PV_len] at hi
    show (nthL ((plaqL H0).map (vecT (nLinks H0))) i).length = _
    rw [nthL_mapQ _ _ i hi]
    exact vecT_len _ _
  have ha := aT_nn β hβ
  have hε := TruncGap.sumA_nn ratR ratO (ProdBridgeE.aT ratR ExpRat.cfQ β) ha (N + 1)
  have hwm : ∀ i, HW.Cert (HW.add (HW.const ratR.one) (HW.neg (wpF G H0 i))) := fun i => (bd_wpF G h hh H0 hN i).1
  have hwp : ∀ i, HW.Cert (HW.add (HW.const ratR.one) (wpF G H0 i)) := fun i => (bd_wpF G h hh H0 hN i).2
  have hK1 : ratO.le ratR.zero K1 := TMZ.nn_add ratR ratO _ _ one_nn hε
  have hdiff : ratO.le ratR.zero (ratR.add K1 (ratR.neg ratR.one)) :=
    TMZ.nn_eq ratR ratO (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1)) _ (by
      show _ = ratR.add (ratR.add ratR.one (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1))) (ratR.neg ratR.one)
      generalize PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1) = z
      lib_ring) hε
  have bU := bd_up ratR ratO HW ratR.one K1 hdiff Up bp
  have bW := TruncZdE.w_bndT ratR ratO HW one_nn (wpF G H0) (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1) hwm hwp ha yi
  have hq0 : ratO.le ratR.zero WSplit.hq :=
    PlaqW.inv_nn _ (TMZ.nn_add ratR ratO _ _ one_nn one_nn) HaarGenE.two_ne'
  exact GapVolE.vol_step_E ratR ratO HW WilsonZdE.ratF (DupGenM.dupGen G h hh (nLinks H0)) one_nn ExpRat.one_ne
    WSplit.hq WSplit.hq_two hq0 (PV H0) hlen p (nthL (PV H0) yi) hpL (hlen yi hyP) hpq
    (fun i => PowCertE.sumC ratR ratO HW (ProdBridgeE.aT ratR ExpRat.cfQ β) (wpF G H0 i) (N + 1)) Up yi ratR.one m κ
    (PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1)) K1 u x y (4 * 24) Rr
    (fun i => dep_weights G h hh H0 _ (N + 1) i) hUp (dep_wT G h hh H0 _ (N + 1) yi hyP)
    one_nn (ratO.le_refl _) hm hmne hm1 hκ1 hκm
    (TruncZdE.w_lowT ratR ratO HW one_nn (wpF G H0) _ (N + 1) m hwm hwp ha hmε) hε
    (fun i => (PowCertE.cert_sumC ratR ratO HW one_nn (wpF G H0 i) (hwm i) (hwp i) _ ha (N + 1)).1)
    (fun i => (PowCertE.cert_sumC ratR ratO HW one_nn (wpF G H0 i) (hwm i) (hwp i) _ ha (N + 1)).2)
    hK1 bU.1 bU.2 bW.1 bW.2 hu0 hu1 hx hy hdegT hsmall hxy hfar M hM (by rw [hM]; exact hyP) hMy

end

end VolTorus

#print axioms VolTorus.dep_wC
#print axioms VolTorus.bd_up
#print axioms VolTorus.dep_wT
#print axioms VolTorus.vol_step_T
