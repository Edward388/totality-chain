/-
  ym/ObsVal — T45, CL3, local observables, step 9: the infinite volume value of every product of plaquettes.
    qo_ca      the insertion of a product of plaquettes is Cauchy in the order of truncation, in every box
    mo         the mean of a product of plaquettes at a finite order of truncation, a quotient of two rational numbers
    obs_ca     in each box the mean is Cauchy in the order of truncation
    inf_obs    **after a closed box: for every cube of side 2^c and every δ > 0 there is a side c' such that for every product of
               plaquettes in the cube, of any number and any planes, and any two boxes with sides c' times powers of two, the means differ
               by at most δ at all large orders of truncation**
    inf_obs_small   for small β there is no further hypothesis
  The side c' depends on c and δ only, not on the product.  So every product of plaquettes has an infinite volume value, as a Cauchy net,
  with explicit sides.  That some box closes is a hypothesis in inf_obs (OneCell, open).  No choice is made and no real number is formed.
  Lean 4 core only, no axioms.
-/
import ym.ObsShape
import ym.InfMean

namespace ObsVal

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing HaarGenP HaarGenI SphPos IntPos LinkOut SliceKer LatKer BoxKer StepAct TrBox LimLe GSeq
open TwistGap UnitAct
open TwistBox (St pls sg)
open RadMom (ab)
open YMChain (Pos)
open TrunProd (ab_mul2 ab_self)
open ExpProdE (expR)
open ExpRat (cfQ)
open SU2Char (cN)
open GBox (nG ix Act pt)
open BoxDbl (b2 b2_nn)
open ClosedStep (F0 sd)
open TrIns (cf_st)
open FluxSwap (PF)
open ClosedCyc (l Start)
open ExpLoss (lnn ep ep_nn)
open WedgeConv (Mj)
open MeanStep (pf_ge)
open MeanLim (ep_dn mj_pow sd_inj)
open ShapeLim (sh)
open InfMean (Ca ca_int exp_two sg_ab lq_u ba_nn pf_ca qq qq_ca ca_two me_q index_of)
open ObsSwap (Oz OkS OkM oks_tl vP qo qI qi_val)
open ObsCube (MO qo_bd sm_ok sm_sd)
open ObsShape (obs_shape)

/-- the product is at most 1 -/
theorem vp_ab (s : St) (u : St → Nat → H4 Q) (hu : ∀ z μ, qn ratR (u z μ) = ratR.one) : ∀ w : Oz, ab ratR ratO (vP s (sg F0) u w) ratR.one
  | [] => ab_self _ one_nn
  | e :: w => by
    have a := ab_mul2 _ _ _ _ (ab_mul2 _ _ _ _ (ab_self _ one_nn) (sg_ab e.1 e.2)) (re4_ab _ _ _ _ (hu e.1 e.2.1) (hu (GBox.nx s e.1 e.2.1) e.2.2) (hu (GBox.nx s e.1 e.2.2) e.2.1) (hu e.1 e.2.2))
    have q := ab_mul2 _ _ _ _ a (vp_ab s u hu w)
    rw [show ratR.mul (ratR.mul (ratR.mul ratR.one ratR.one) ratR.one) ratR.one = ratR.one by lib_ring] at q
    exact q

section
variable (s : St) (β : Q) (hβ : ratO.le ratR.zero β)
include hβ

/-- **the insertion of a product** -/
theorem qo_ca (w : Oz) (hw : OkS s w) : Ca (qo s (sg F0) β w) :=
  ca_int (nG s) (fun m => qI s (sg F0) β m w) (fun δ hδ => by
    obtain ⟨N, h⟩ := exp_two (bA s β) (ba_nn s β hβ) δ hδ
    refine ⟨N, fun i c hc uc => ?_⟩
    have ev : ∀ m, evC SU2.N (qI s (sg F0) β m w) c =
        ratR.mul (vP s (sg F0) (fun z μ => lq c (ix s z μ)) w) (expR ratR cfQ (2 * m + 1) (Act s (sg F0) β (fun z μ => lq c (ix s z μ)))) := fun m => by
      rw [qi_val s (sg F0) β m w hw c hc uc, show ratR.mul (cfQ (od m)) (cN ratR (od m)) = cfQ (2 * m + 1) from cf_st (2 * m + 1), ← e_norm]
      generalize cfQ (2 * m + 1) = x1
      generalize vP s (sg F0) (fun z μ => lq c (ix s z μ)) w = x2
      generalize PolyJensen.E ratR (Act s (sg F0) β (fun z μ => lq c (ix s z μ))) (2 * m + 1) = x3
      lib_ring
    have pb := vp_ab s (fun z μ => lq c (ix s z μ)) (fun z μ => lq_u c uc (ix s z μ)) w
    rw [ev, ev]
    have k := h (N + (i + i) + 1) (N + 1) _ (act_ab s (sg F0) sg_ab β hβ _ (fun z μ => lq_u c uc (ix s z μ)))
    rw [show N + (N + (i + i) + 1) = 2 * (N + i) + 1 by lib_nat, show N + (N + 1) = 2 * N + 1 by lib_nat] at k
    have r := ab_mul2 _ _ _ _ pb k
    rw [ratR.one_mul] at r
    generalize vP s (sg F0) (fun z μ => lq c (ix s z μ)) w = x2 at *
    generalize expR ratR cfQ (2 * (N + i) + 1) (Act s (sg F0) β (fun z μ => lq c (ix s z μ))) = y1 at *
    generalize expR ratR cfQ (2 * N + 1) (Act s (sg F0) β (fun z μ => lq c (ix s z μ))) = y2 at *
    rw [show ratR.add (ratR.mul x2 y1) (ratR.neg (ratR.mul x2 y2)) = ratR.mul x2 (ratR.add y1 (ratR.neg y2)) by lib_ring]
    exact r)

end

/-- the mean of the product w at the order m of truncation -/
abbrev mo (g : Q) (s : St) (w : Oz) : Sq := qq (qo s (sg F0) (b2 g) w) (PF s F0 (b2 g))

/-- **Cauchy in the order of truncation** -/
theorem obs_ca (g : Q) (hg : ratO.le ratR.zero g) (m a b d t : Nat) (ha : m ≤ a) (hb : m ≤ b) (hd : m ≤ d) (ht : m ≤ t) (w : Oz) (hw : OkM m w) : Ca (mo g (sd a, sd b, sd d, sd t) w) := by
  have h1 := qo_ca (sd a, sd b, sd d, sd t) (b2 g) (b2_nn g hg) w (sm_ok m _ (sm_sd m a b d t ha hb hd ht) w hw)
  have h2 := pf_ca (sd a, sd b, sd d, sd t) (b2 g) (b2_nn g hg)
  exact qq_ca _ _ h1 h2 (qo_bd g hg m a b d t ha hb hd ht w hw) (pf_ge g hg a b d t) (ca_two _ _ h1 h2)

theorem ep_an (j : Nat) : ∀ c, ratO.le (ep (j + c)) (ep j)
  | 0 => ratO.le_refl _
  | c + 1 => ratO.le_trans _ _ _ (ep_dn (j + c)) (ratO.le_trans _ _ _ (GramCorr.mr _ _ _ (ClosedCyc.le_dec (.l 6483) .o (by decide +kernel)) (ep_nn (j + c)))
      (ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (ratR.one_mul _)) (ep_an j c)))

/-- **one value for all large boxes, for every product of plaquettes in the cube** -/
theorem inf_obs (g : Q) (hg : ratO.le ratR.zero g) (n r : Nat) (hr : r = Mj (n + 2)) (h : Start g (r, r, r, r)) (c : Nat) (δ : Q) (hδ : Pos ratR ratO δ) :
    ∃ j, ∀ w, OkM (Mj c) w → ∀ n0 n1 n2 n3 k0 k1 k2 k3, ∃ m, ∀ i,
      ab ratR ratO (ratR.add (mo g (sh (ClosedCyc.dn r (j + 3)) n0 n1 n2 n3) w (m + i)) (ratR.neg (mo g (sh (ClosedCyc.dn r (j + 3)) k0 k1 k2 k3) w (m + i)))) δ := by
  obtain ⟨e, he, e2⟩ := half δ hδ
  have C0 := add_nn _ _ (lnn 420000) (lnn 420000)
  obtain ⟨j, hj⟩ := index_of (ratR.add (l 420000) (l 420000)) e C0 he
  refine ⟨j + c, fun w hw n0 n1 n2 n3 k0 k1 k2 k3 => ?_⟩
  obtain ⟨m, hm⟩ := me_q _ _ _ _ _ (pf_ge g hg _ _ _ _) (pf_ge g hg _ _ _ _) (obs_shape g hg c (n + 2) r hr h (j + c) (n + j + 3) (by lib_nat) n0 n1 n2 n3 k0 k1 k2 k3 w hw) e he
  refine ⟨m, fun i => RadMom.ab_le ratR ratO _ _ _ (hm i) ?_⟩
  have x := ep_an (j + 3) c
  rw [show j + 3 + c = j + c + 3 by lib_nat] at x
  have y := ratO.le_trans _ _ _ (LimLe.le_mulr _ _ _ C0 x) hj
  rw [← e2]
  refine ratO.add_le_add _ _ _ _ (ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) y) (ratO.le_refl _)
  generalize l 420000 = u
  generalize ep (j + c + 3) = x
  lib_ring

/-- **small β, no further hypothesis** -/
theorem inf_obs_small : ∃ G0, Pos ratR ratO G0 ∧ ∀ g, ratO.le ratR.zero g → ratO.le (b2 g) G0 → ∃ r, ∀ c δ, Pos ratR ratO δ →
    ∃ j, ∀ w, OkM (Mj c) w → ∀ n0 n1 n2 n3 k0 k1 k2 k3, ∃ m, ∀ i,
      ab ratR ratO (ratR.add (mo g (sh (ClosedCyc.dn r (j + 3)) n0 n1 n2 n3) w (m + i)) (ratR.neg (mo g (sh (ClosedCyc.dn r (j + 3)) k0 k1 k2 k3) w (m + i)))) δ := by
  obtain ⟨G0, p0, k, h⟩ := RateLoc.one_small'
  refine ⟨G0, p0, fun g hg hl => ?_⟩
  obtain ⟨n0, e0, o⟩ := BandReach.one_of_ls g k (h g hg hl)
  have s := FallIff.one_sym g hg n0 o
  have e5 := ClosedCyc.sd_pow n0 (k + 2) e0 5
  exact ⟨_, fun c δ hδ => inf_obs g hg (k + 3) _ (sd_inj _ _ (e5.trans (mj_pow (k + 3 + 2)).symm)) s c δ hδ⟩

end ObsVal

#print axioms ObsVal.qo_ca
#print axioms ObsVal.obs_ca
#print axioms ObsVal.inf_obs
#print axioms ObsVal.inf_obs_small
