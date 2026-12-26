/-
  ym/InfMean — T45, CL3, the mean of a plaquette, step 4: the infinite volume value.
    ca_int     integrals of functions that are uniformly Cauchy in the order of truncation are Cauchy
    pf_ca, qp_ca   the partition function and the insertion of a plaquette are Cauchy in the order of truncation, in every box
    mq         the mean of a plaquette at a finite order of truncation, a quotient of two rational numbers
    inf_mean   **after a closed box: for every δ > 0 there is a side c such that for any two boxes with sides c times powers of two, of any
               shapes and sizes, the means of a plaquette of any plane differ by at most δ at all large orders of truncation**
    mean_ca    in each box the mean is Cauchy in the order of truncation
    inf_small  for small β there is no further hypothesis
  So the infinite volume value of the mean exists as a Cauchy net, with explicit side for given δ (index_of).  That some box closes is a
  hypothesis in inf_mean.  No choice is made and no real number is formed.  Lean 4 core only, no axioms.
-/
import ym.ShapeLim

namespace InfMean

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing HaarGenP HaarGenI SphPos IntPos LinkOut SliceKer LatKer BoxKer StepAct TrBox LimLe GSeq
open TwistGap UnitAct
open TwistBox (St pls YL sg)
open RadMom (ab ab_add)
open YMChain (Pos)
open TrunProd (ab_mul2 ab_self)
open ExpProdE (sumR expR)
open LinkIntegral (pwR)
open ExpRat (cfQ)
open SU2Char (cN)
open GBox (InS nG ix Act pl pt stG Lg)
open PlaqMean (qp iP iP_val lk)
open BoxDbl (b2 b2_nn)
open ClosedStep (F0 sd)
open FluxSwap (PF)
open ClosedCyc (l le_dec Start)
open ExpLoss (ep ep_nn ep_le lnn)
open WedgeConv (Mj)
open InsSwap (O)
open MeanStep (Me Ge MB pf_ge q_bd)
open MeanLim (ep_dn sd_inj mj_pow i0)
open ShapeLim (sh shape_two)
open TrIns (cf_st)

/-- Cauchy, with one index for all later ones -/
def Ca (a : Sq) : Prop := ∀ δ, Pos ratR ratO δ → ∃ m, ∀ i, ab ratR ratO (ratR.add (a (m + i)) (ratR.neg (a m))) δ

/-! ## the exponential -/

theorem sub_ab (x y z e : Q) (h : ab ratR ratO (ratR.add x (ratR.neg z)) e) (k : ab ratR ratO (ratR.add y (ratR.neg z)) e) : ab ratR ratO (ratR.add x (ratR.neg y)) (ratR.add e e) := by
  have q := ab_add ratR ratO _ _ _ _ h (ab_neg _ _ k)
  rw [show ratR.add (ratR.add x (ratR.neg z)) (ratR.neg (ratR.add y (ratR.neg z))) = ratR.add x (ratR.neg y) by lib_ring] at q
  exact q

theorem exp_ca (B : Q) (hB : ratO.le ratR.zero B) (δ : Q) (hδ : Pos ratR ratO δ) :
    ∃ N, ∀ d x, ab ratR ratO x B → ab ratR ratO (ratR.add (expR ratR cfQ (N + d) x) (ratR.neg (expR ratR cfQ N x))) δ := by
  obtain ⟨e, he, e2⟩ := half δ hδ
  obtain ⟨N, hN⟩ := ZCauchy.tail_N1 B e (to_nn _ hB) (to_nn _ he.1) he.2
  refine ⟨N, fun d x hx => ?_⟩
  have t : ratO.le (sumR ratR (fun j => ratR.mul (cfQ (j + (N + 1))) (pwR ratR B (j + (N + 1)))) d) (ratR.add e e) := hN d
  have a := RadMom.ab_le ratR ratO _ _ _ (ab_sum (fun j => ratR.mul (cfQ (j + (N + 1))) (pwR ratR x (j + (N + 1)))) _ (fun j => ab_mul2 _ _ _ _ (ab_self _ (ExpRat.cfQ_nn _)) (ab_pw x B hx _)) d) t
  rw [e2] at a
  rw [ExpProdTail.tail_split ratR cfQ x N d]
  generalize sumR ratR (fun j => ratR.mul (cfQ (j + (N + 1))) (pwR ratR x (j + (N + 1)))) d = u at *
  rw [show ratR.add (ratR.add (expR ratR cfQ N x) u) (ratR.neg (expR ratR cfQ N x)) = u by lib_ring]
  exact a

/-- two orders after N -/
theorem exp_two (B : Q) (hB : ratO.le ratR.zero B) (δ : Q) (hδ : Pos ratR ratO δ) :
    ∃ N, ∀ d d' x, ab ratR ratO x B → ab ratR ratO (ratR.add (expR ratR cfQ (N + d) x) (ratR.neg (expR ratR cfQ (N + d') x))) δ := by
  obtain ⟨e, he, e2⟩ := half δ hδ
  obtain ⟨N, h⟩ := exp_ca B hB e he
  refine ⟨N, fun d d' x hx => ?_⟩
  rw [← e2]
  exact sub_ab _ _ _ _ (h d x hx) (h d' x hx)

/-! ## integrals -/

theorem ca_int (n : Nat) (F : Nat → MP) (h : ∀ δ, Pos ratR ratO δ → ∃ m, ∀ i (c : Cf), c.length = n → UC c → ab ratR ratO (ratR.add (evC SU2.N (F (m + i)) c) (ratR.neg (evC SU2.N (F m) c))) δ) :
    Ca (fun m => integN SU2 haarSU2 n (F m)) := fun δ hδ => by
  obtain ⟨m, hm⟩ := h δ hδ
  refine ⟨m, fun i => ?_⟩
  have q := int_ab n (IntCS.lin ratR.one (ratR.neg ratR.one) (F (m + i)) (F m)) δ (fun c hc uc => by
    have a := hm i c hc uc
    rw [IntCS.ev_lin]
    generalize evC SU2.N (F (m + i)) c = x at *
    generalize evC SU2.N (F m) c = y at *
    rw [show ratR.add (ratR.mul ratR.one x) (ratR.mul (ratR.neg ratR.one) y) = ratR.add x (ratR.neg y) by lib_ring]
    exact a)
  rw [GramCorr.int_l] at q
  show ab ratR ratO (ratR.add (integN SU2 haarSU2 n (F (m + i))) (ratR.neg (integN SU2 haarSU2 n (F m)))) δ
  generalize integN SU2 haarSU2 n (F (m + i)) = x at *
  generalize integN SU2 haarSU2 n (F m) = y at *
  rw [show ratR.add (ratR.mul ratR.one x) (ratR.mul (ratR.neg ratR.one) y) = ratR.add x (ratR.neg y) by lib_ring] at q
  exact q

theorem sg_ab (z : St) (p : Nat × Nat) : ab ratR ratO (sg F0 z p) ratR.one := ab_self _ one_nn

theorem lq_u (c : Cf) (uc : UC c) (i : Nat) : qn ratR (lq c i) = ratR.one := lq_un c i uc

section
variable (s : St) (β : Q) (hβ : ratO.le ratR.zero β)
include hβ

theorem ba_nn : ratO.le ratR.zero (bA s β) := RadMom.ab_nn ratR ratO _ _ (act_ab s (sg F0) sg_ab β hβ (fun _ _ => ⟨ratR.one, ⟨ratR.zero, ratR.zero, ratR.zero⟩⟩) (fun _ _ => RectStokes.qo_un ratR))

/-- **the partition function** -/
theorem pf_ca : Ca (PF s F0 β) := by
  have q := ca_int (nG s) (fun m => mpMul (mpC (cfQ (od m))) (Eh (YL 2 β (Lg s (sg F0))) (od m))) (fun δ hδ => by
    obtain ⟨N, h⟩ := exp_two (bA s β) (ba_nn s β hβ) δ hδ
    refine ⟨N, fun i c hc uc => ?_⟩
    rw [TrBox.ev_sc, TrBox.ev_sc, GBox.zg_val s (sg F0) β (od (N + i)) c hc uc, GBox.zg_val s (sg F0) β (od N) c hc uc, e_norm, e_norm]
    have k := h (N + (i + i) + 2) (N + 2) _ (act_ab s (sg F0) sg_ab β hβ _ (fun z μ => lq_u c uc (ix s z μ)))
    rw [show N + (N + (i + i) + 2) = od (N + i) by
      show _ = 2 * (N + i) + 2
      lib_nat, show N + (N + 2) = od N by
      show _ = 2 * N + 2
      lib_nat] at k
    exact k)
  intro δ hδ
  obtain ⟨m, hm⟩ := q δ hδ
  refine ⟨m, fun i => ?_⟩
  have e : ∀ m, PF s F0 β m = integN SU2 haarSU2 (nG s) (mpMul (mpC (cfQ (od m))) (Eh (YL 2 β (Lg s (sg F0))) (od m))) := fun m => zn_int s (sg F0) β m
  rw [e, e]
  exact hm i

/-- **the insertion of a plaquette** -/
theorem qp_ca (z : St) (hz : InS s z) (p : Nat × Nat) (hp : p ∈ pls) : Ca (qp s (sg F0) β z p) :=
  ca_int (nG s) (fun m => iP s (sg F0) β m [lk s (sg F0) z p]) (fun δ hδ => by
    obtain ⟨N, h⟩ := exp_two (bA s β) (ba_nn s β hβ) δ hδ
    refine ⟨N, fun i c hc uc => ?_⟩
    have ev : ∀ m, evC SU2.N (iP s (sg F0) β m [lk s (sg F0) z p]) c =
        ratR.mul (pt s (sg F0) ratR.one (fun z μ => lq c (ix s z μ)) z p) (expR ratR cfQ (2 * m + 1) (Act s (sg F0) β (fun z μ => lq c (ix s z μ)))) := fun m => by
      rw [iP_val s (sg F0) β m z hz p hp c hc uc, show ratR.mul (cfQ (od m)) (cN ratR (od m)) = cfQ (2 * m + 1) from cf_st (2 * m + 1), ← e_norm]
      generalize cfQ (2 * m + 1) = x1
      generalize pt s (sg F0) ratR.one (fun z μ => lq c (ix s z μ)) z p = x2
      generalize PolyJensen.E ratR (Act s (sg F0) β (fun z μ => lq c (ix s z μ))) (2 * m + 1) = x3
      lib_ring
    have pb : ab ratR ratO (pt s (sg F0) ratR.one (fun z μ => lq c (ix s z μ)) z p) ratR.one := by
      have a := ab_mul2 _ _ _ _ (ab_mul2 _ _ _ _ (ab_self _ one_nn) (sg_ab z p)) (re4_ab _ _ _ _ (lq_u c uc (ix s z p.1)) (lq_u c uc (ix s (GBox.nx s z p.1) p.2)) (lq_u c uc (ix s (GBox.nx s z p.2) p.1)) (lq_u c uc (ix s z p.2)))
      rw [show ratR.mul (ratR.mul ratR.one ratR.one) ratR.one = ratR.one by lib_ring] at a
      exact a
    rw [ev, ev]
    have k := h (N + (i + i) + 1) (N + 1) _ (act_ab s (sg F0) sg_ab β hβ _ (fun z μ => lq_u c uc (ix s z μ)))
    rw [show N + (N + (i + i) + 1) = 2 * (N + i) + 1 by lib_nat, show N + (N + 1) = 2 * N + 1 by lib_nat] at k
    have r := ab_mul2 _ _ _ _ pb k
    rw [ratR.one_mul] at r
    generalize pt s (sg F0) ratR.one (fun z μ => lq c (ix s z μ)) z p = x2 at *
    generalize expR ratR cfQ (2 * (N + i) + 1) (Act s (sg F0) β (fun z μ => lq c (ix s z μ))) = y1 at *
    generalize expR ratR cfQ (2 * N + 1) (Act s (sg F0) β (fun z μ => lq c (ix s z μ))) = y2 at *
    rw [show ratR.add (ratR.mul x2 y1) (ratR.neg (ratR.mul x2 y2)) = ratR.mul x2 (ratR.add y1 (ratR.neg y2)) by lib_ring]
    exact r)

end

/-! ## quotients -/

theorem ge_pos (a : Q) (h : ratO.le ratR.one a) : Pos ratR ratO a := by
  have r := pos_add ratR.one _ one_pos (UVRec.to_sub ratR ratO _ _ h)
  rw [show ratR.add ratR.one (ratR.add a (ratR.neg ratR.one)) = a by lib_ring] at r
  exact r

theorem inv_ab (a : Q) (h : ratO.le ratR.one a) : ab ratR ratO (invQ a) ratR.one := by
  have p := ge_pos a h
  have i0 := inv_nn a p
  have e : ratR.mul a (invQ a) = ratR.one := mul_invQ a p.2
  have k : ratO.le (invQ a) ratR.one := by
    have q := GramCorr.mr _ _ _ h i0
    rw [e, ratR.one_mul] at q
    exact q
  exact RadMom.ab_le ratR ratO _ _ _ (ab_self _ i0) k

/-- the quotient of two sequences -/
def qq (a A : Sq) : Sq := fun m => ratR.mul (a m) (invQ (A m))

theorem qq_ca (a A : Sq) (ha : Ca a) (hA : Ca A) (ba : Bd a) (gA : Ge A) (sa : ∀ δ, Pos ratR ratO δ → ∃ m, ∀ i, ab ratR ratO (ratR.add (a (m + i)) (ratR.neg (a m))) δ ∧
    ab ratR ratO (ratR.add (A (m + i)) (ratR.neg (A m))) δ) : Ca (qq a A) := fun δ hδ => by
  obtain ⟨B, B0, hB⟩ := ba
  obtain ⟨e, he, e2⟩ := part (ratR.add ratR.one B) δ (pos_add _ _ one_pos B0) hδ
  obtain ⟨m, hm⟩ := sa e he
  refine ⟨m, fun i => ?_⟩
  obtain ⟨h1, h2⟩ := hm i
  have j1 := inv_ab _ (gA.ge (m + i))
  have j2 := inv_ab _ (gA.ge m)
  have e1 : ratR.mul (A (m + i)) (invQ (A (m + i))) = ratR.one := mul_invQ _ (ge_pos _ (gA.ge (m + i))).2
  have e3 : ratR.mul (A m) (invQ (A m)) = ratR.one := mul_invQ _ (ge_pos _ (gA.ge m)).2
  have p := ab_mul2 _ _ _ _ h1 j1
  have q := ab_mul2 _ _ _ _ (ab_mul2 _ _ _ _ (hB m) (ab_mul2 _ _ _ _ j1 j2)) (ab_neg _ _ h2)
  have r := ab_add ratR ratO _ _ _ _ p q
  unfold qq
  generalize a (m + i) = a1 at *
  generalize a m = a2 at *
  generalize A (m + i) = b1 at *
  generalize A m = b2' at *
  generalize invQ b1 = i1 at *
  generalize invQ b2' = i2 at *
  rw [show ratR.add (ratR.mul e ratR.one) (ratR.mul (ratR.mul B (ratR.mul ratR.one ratR.one)) e) = ratR.mul (ratR.add ratR.one B) e by lib_ring, e2] at r
  have f : ratR.add (ratR.mul (ratR.add a1 (ratR.neg a2)) i1) (ratR.mul (ratR.mul a2 (ratR.mul i1 i2)) (ratR.neg (ratR.add b1 (ratR.neg b2')))) = ratR.add (ratR.mul a1 i1) (ratR.neg (ratR.mul a2 i2)) := by
    refine Eq.trans (b := ratR.add (ratR.add (ratR.mul a1 i1) (ratR.neg (ratR.mul a2 i1))) (ratR.add (ratR.mul (ratR.mul a2 i1) (ratR.mul b2' i2)) (ratR.neg (ratR.mul (ratR.mul a2 i2) (ratR.mul b1 i1))))) (by lib_ring) ?_
    rw [e1, e3]
    lib_ring
  rw [f] at r
  exact r

/-- one index for two sequences -/
theorem ca_two (a A : Sq) (ha : Ca a) (hA : Ca A) (δ : Q) (hδ : Pos ratR ratO δ) : ∃ m, ∀ i, ab ratR ratO (ratR.add (a (m + i)) (ratR.neg (a m))) δ ∧ ab ratR ratO (ratR.add (A (m + i)) (ratR.neg (A m))) δ := by
  obtain ⟨e, he, e2⟩ := half δ hδ
  obtain ⟨m, hm⟩ := ha e he
  obtain ⟨m', hm'⟩ := hA e he
  refine ⟨m + m', fun i => ?_⟩
  rw [← e2]
  constructor
  · have p := hm (m' + i)
    rw [show m + (m' + i) = m + m' + i by lib_nat] at p
    exact sub_ab _ _ _ _ p (hm m')
  · have p := hm' (m + i)
    have q := hm' m
    rw [show m' + (m + i) = m + m' + i by lib_nat] at p
    rw [show m' + m = m + m' by lib_nat] at q
    exact sub_ab _ _ _ _ p q

/-- **the comparison, divided** -/
theorem me_q (a A c B : Sq) (e : Q) (gA : Ge A) (gB : Ge B) (h : Me a A c B e) (δ : Q) (hδ : Pos ratR ratO δ) :
    ∃ m, ∀ i, ab ratR ratO (ratR.add (qq a A (m + i)) (ratR.neg (qq c B (m + i)))) (ratR.add e δ) := by
  have key : ∀ (a c A B : Q), ratO.le ratR.one A → ratO.le ratR.one B → ratO.le (ratR.mul a B) (ratR.add (ratR.add (ratR.mul c A) (ratR.mul e (ratR.mul A B))) δ) →
      ratO.le (ratR.mul a (invQ A)) (ratR.add (ratR.mul c (invQ B)) (ratR.add e δ)) := fun a c A B h1 h2 k => by
    have i1 := inv_nn A (ge_pos A h1)
    have i2 := inv_nn B (ge_pos B h2)
    have j1 := (inv_ab A h1).1
    have j2 := (inv_ab B h2).1
    have e1 : ratR.mul A (invQ A) = ratR.one := mul_invQ _ (ge_pos _ h1).2
    have e3 : ratR.mul B (invQ B) = ratR.one := mul_invQ _ (ge_pos _ h2).2
    have p := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ i1 i2) (UVRec.to_sub ratR ratO _ _ k)
    have q := ratO.mul_nonneg _ _ hδ.1 (UVRec.to_sub ratR ratO _ _ j1)
    have r := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ hδ.1 i1) (UVRec.to_sub ratR ratO _ _ j2)
    generalize invQ A = i at *
    generalize invQ B = j at *
    refine UVRec.of_cert ratR ratO _ _ _ (add_nn _ _ p (add_nn _ _ q r)) ?_
    refine Eq.symm (Eq.trans (b := ratR.add (ratR.add (ratR.mul (ratR.mul c j) (ratR.mul A i)) (ratR.add (ratR.mul e (ratR.mul (ratR.mul A i) (ratR.mul B j))) δ)) (ratR.neg (ratR.mul (ratR.mul a i) (ratR.mul B j)))) (by lib_ring) ?_)
    rw [e1, e3]
    lib_ring
  obtain ⟨m, hm⟩ := h.up δ hδ
  obtain ⟨m', hm'⟩ := h.lo δ hδ
  refine ⟨m + m', fun i => ?_⟩
  have p := hm (m' + i)
  have q := hm' (m + i)
  rw [← (two_ix m m' i).1] at p
  rw [← (two_ix m m' i).2] at q
  have u := key _ _ _ _ (gA.ge (m + m' + i)) (gB.ge (m + m' + i)) p
  have v := key (c (m + m' + i)) (a (m + m' + i)) _ _ (gB.ge (m + m' + i)) (gA.ge (m + m' + i)) (by
    rw [ratR.mul_comm (B (m + m' + i)) (A (m + m' + i))]
    exact q)
  unfold qq
  generalize ratR.mul (a (m + m' + i)) (invQ (A (m + m' + i))) = x at *
  generalize ratR.mul (c (m + m' + i)) (invQ (B (m + m' + i))) = y at *
  constructor
  · refine UVRec.of_cert ratR ratO _ _ _ (UVRec.to_sub ratR ratO _ _ u) ?_
    lib_ring
  · refine UVRec.of_cert ratR ratO _ _ _ (UVRec.to_sub ratR ratO _ _ v) ?_
    lib_ring

/-! ## the side for a given δ -/

theorem ca_nn : ∀ n, ratO.le ratR.zero (castN ratR n)
  | 0 => ratO.le_refl _
  | n + 1 => add_nn _ _ one_nn (ca_nn n)

theorem ep_alg (x y v n : Q) (hx : ratO.le ratR.zero x) (hn : ratO.le ratR.zero n) (h : ratO.le y (ratR.mul v x)) (h1 : ratO.le v ratR.one)
    (h2 : ratO.le (ratR.mul v (ratR.add ratR.one (ratR.add ratR.one ratR.one))) (ratR.add ratR.one ratR.one)) :
    ratO.le (ratR.mul y (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one n)))) (ratR.mul x (ratR.add ratR.one (ratR.add ratR.one n))) := by
  have a := GramCorr.mr _ _ _ h (add_nn _ _ one_nn (add_nn _ _ one_nn (add_nn _ _ one_nn hn)))
  have b := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ hx hn) (UVRec.to_sub ratR ratO _ _ h1)
  have c := ratO.mul_nonneg _ _ hx (UVRec.to_sub ratR ratO _ _ h2)
  refine ratO.le_trans _ _ _ a (UVRec.of_cert ratR ratO _ _ _ (add_nn _ _ b c) ?_)
  lib_ring

theorem ep_alg0 (x v : Q) (h : ratO.le x v) (h2 : ratO.le (ratR.mul v (ratR.add ratR.one ratR.one)) ratR.one) :
    ratO.le (ratR.mul x (ratR.add ratR.one (ratR.add ratR.one ratR.zero))) ratR.one := by
  have a := GramCorr.mr _ _ _ h (add_nn _ _ one_nn one_nn)
  refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) (ratO.le_trans _ _ _ a h2)
  lib_ring

theorem ep_zero : ratO.le (ratR.mul (ep 0) (ratR.add ratR.one (ratR.add ratR.one ratR.zero))) ratR.one :=
  ep_alg0 (ep 0) (l 100) (ep_le 0) (le_dec (.mul (.l 100) (.add .o .o)) .o (by decide +kernel))

theorem ep_succ (x y n : Q) (hx : ratO.le ratR.zero x) (hn : ratO.le ratR.zero n) (h : ratO.le y (ratR.mul (l 6483) x))
    (k : ratO.le (ratR.mul x (ratR.add ratR.one (ratR.add ratR.one n))) ratR.one) : ratO.le (ratR.mul y (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one n)))) ratR.one :=
  ratO.le_trans _ _ _ (ep_alg x y (l 6483) n hx hn h (le_dec (.l 6483) .o (by decide +kernel)) (le_dec (.mul (.l 6483) (.add .o (.add .o .o))) (.add .o .o) (by decide +kernel))) k

/-- ep j ≤ 1 / (j + 2) -/
theorem ep_inv : ∀ j, ratO.le (ratR.mul (ep j) (ratR.add ratR.one (ratR.add ratR.one (castN ratR j)))) ratR.one
  | 0 => ep_zero
  | j + 1 => ep_succ (ep j) (ep (j + 1)) (castN ratR j) (ep_nn j) (ca_nn j) (ep_dn j) (ep_inv j)

/-- **an index for given δ** -/
theorem index_of (C δ : Q) (hC : ratO.le ratR.zero C) (hδ : Pos ratR ratO δ) : ∃ j, ratO.le (ratR.mul C (ep (j + 3))) δ := by
  obtain ⟨t, ht, e⟩ := part δ (ratR.add ratR.one C) hδ (pos_add _ _ one_pos hC)
  obtain ⟨n, hn⟩ := LibRatArch.rat_arch t
  have hn' : ratO.le t (castN ratR n) := hn
  refine ⟨n, ?_⟩
  have k := ep_inv (n + 3)
  have x0 := ep_nn (n + 3)
  have w : ratO.le t (ratR.add ratR.one (ratR.add ratR.one (castN ratR (n + 3)))) := by
    refine UVRec.of_cert ratR ratO _ _ _ (add_nn _ _ (UVRec.to_sub ratR ratO _ _ hn') (add_nn _ _ (add_nn _ _ (add_nn _ _ one_nn one_nn) one_nn) (add_nn _ _ one_nn one_nn))) ?_
    show ratR.add (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (castN ratR n)))))) (ratR.neg t) = _
    generalize castN ratR n = y
    lib_ring
  have a := ratO.le_trans _ _ _ (LimLe.le_mulr _ _ _ x0 w) k
  have b := LimLe.le_mulr _ _ _ hδ.1 a
  refine UVRec.of_cert ratR ratO _ _ _ (add_nn _ _ (UVRec.to_sub ratR ratO _ _ b) x0) ?_
  generalize ep (n + 3) = x at *
  refine Eq.symm (Eq.trans (b := ratR.add (ratR.add δ (ratR.neg (ratR.mul x (ratR.mul δ t)))) x) (by lib_ring) ?_)
  rw [e]
  lib_ring

/-! ## the infinite volume value -/

/-- the mean of the plaquette p at the origin at the order m of truncation -/
abbrev mq (g : Q) (s : St) (p : Nat × Nat) : Sq := qq (qp s (sg F0) (b2 g) O p) (PF s F0 (b2 g))

/-- **Cauchy in the order of truncation** -/
theorem mean_ca (g : Q) (hg : ratO.le ratR.zero g) (a b d t : Nat) (p : Nat × Nat) (hp : p ∈ pls) : Ca (mq g (sd a, sd b, sd d, sd t) p) := by
  have h1 := qp_ca (sd a, sd b, sd d, sd t) (b2 g) (b2_nn g hg) O (i0 a b d t) p hp
  have h2 := pf_ca (sd a, sd b, sd d, sd t) (b2 g) (b2_nn g hg)
  exact qq_ca _ _ h1 h2 (q_bd g hg a b d t p hp) (pf_ge g hg a b d t) (ca_two _ _ h1 h2)

/-- **one value for all large boxes** -/
theorem inf_mean (g : Q) (hg : ratO.le ratR.zero g) (i r : Nat) (hr : r = Mj (i + 2)) (h : Start g (r, r, r, r)) (δ : Q) (hδ : Pos ratR ratO δ) :
    ∃ j, ∀ n0 n1 n2 n3 k0 k1 k2 k3 p, p ∈ pls → ∃ m, ∀ i,
      ab ratR ratO (ratR.add (mq g (sh (ClosedCyc.dn r (j + 3)) n0 n1 n2 n3) p (m + i)) (ratR.neg (mq g (sh (ClosedCyc.dn r (j + 3)) k0 k1 k2 k3) p (m + i)))) δ := by
  obtain ⟨e, he, e2⟩ := half δ hδ
  obtain ⟨j, hj⟩ := index_of (ratR.add (l 420000) (l 420000)) e (add_nn _ _ (lnn _) (lnn _)) he
  refine ⟨j, fun n0 n1 n2 n3 k0 k1 k2 k3 p hp => ?_⟩
  obtain ⟨m, hm⟩ := me_q _ _ _ _ _ (pf_ge g hg _ _ _ _) (pf_ge g hg _ _ _ _) (shape_two g hg i r hr h j n0 n1 n2 n3 k0 k1 k2 k3 p hp) e he
  refine ⟨m, fun i => RadMom.ab_le ratR ratO _ _ _ (hm i) ?_⟩
  rw [← e2]
  refine ratO.add_le_add _ _ _ _ (ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) hj) (ratO.le_refl _)
  generalize l 420000 = u
  generalize ep (j + 3) = x
  lib_ring

/-- **small β, no further hypothesis** -/
theorem inf_small : ∃ G0, Pos ratR ratO G0 ∧ ∀ g, ratO.le ratR.zero g → ratO.le (b2 g) G0 → ∃ r, ∀ δ, Pos ratR ratO δ →
    ∃ j, ∀ n0 n1 n2 n3 k0 k1 k2 k3 p, p ∈ pls → ∃ m, ∀ i,
      ab ratR ratO (ratR.add (mq g (sh (ClosedCyc.dn r (j + 3)) n0 n1 n2 n3) p (m + i)) (ratR.neg (mq g (sh (ClosedCyc.dn r (j + 3)) k0 k1 k2 k3) p (m + i)))) δ := by
  obtain ⟨G0, p0, k, h⟩ := RateLoc.one_small'
  refine ⟨G0, p0, fun g hg hl => ?_⟩
  obtain ⟨n0, e0, o⟩ := BandReach.one_of_ls g k (h g hg hl)
  have s := FallIff.one_sym g hg n0 o
  have e5 := ClosedCyc.sd_pow n0 (k + 2) e0 5
  exact ⟨_, fun δ hδ => inf_mean g hg (k + 3) _ (sd_inj _ _ (e5.trans (mj_pow (k + 3 + 2)).symm)) s δ hδ⟩

end InfMean

#print axioms InfMean.exp_ca
#print axioms InfMean.pf_ca
#print axioms InfMean.qp_ca
#print axioms InfMean.qq_ca
#print axioms InfMean.me_q
#print axioms InfMean.index_of
#print axioms InfMean.mean_ca
#print axioms InfMean.inf_mean
#print axioms InfMean.inf_small
