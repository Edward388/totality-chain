/-
  ym/ClosedStep — T45, CL1-b3, step 4b, route 3, step 3-5b1e: the losses and the flux ratios of one box determine those of the box with one side doubled.
  bb r is the box with the sides 4 (r_i + 1).  A state Sta g r c u of the box consists of eight inequalities, up to vanishing errors (ym/LimLe):
    Z(side i halved)² ≤ c_i Z for the four sides, Z the partition function without flux;
    Zp ≥ u_1 Z, Zq ≥ u_2 Z, Z2 ≥ u_3 Zp, Z2 ≥ u_4 Zq for the fluxes p = (1, 2), q = (0, 3) and both.
    step3      **from a state of the box r to a state of the box with the side 3 doubled**, under explicit inequalities between the constants (Cond)
    ex_a, ex_b the two exchanges of the flux planes carry states to states, so that every side can be doubled
  No loss is assumed at any other box.  Lean 4 core only, no axioms.
-/
import ym.LossLim
import ym.FluxSwap

namespace ClosedStep

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing SliceKer SliceFlux SliceTwist LatKer BoxKer StepAct TrunProd TrBox TrFlux LimLe GSeq BoxIter SliceIter BoxDbl SideLim LossLim FluxSwap
open TwistBox (St)
open RadMom (ab)
open ExpRat (cfQ)
open TimeLay (pr)
open YMChain (Pos)

/-! ## sequences -/

theorem le_cg (a a' b b' : Sq) (ha : ∀ m, a m = a' m) (hb : ∀ m, b m = b' m) (h : Le a b) : Le a' b' :=
  le_tran _ _ _ (le_eq _ _ (fun m => (ha m).symm)) (le_tran _ _ _ h (le_eq _ _ hb))

/-- the multiple -/
def cm (c : Q) (a : Sq) : Sq := fun m => ratR.mul c (a m)
/-- the square -/
def sq (a : Sq) : Sq := fun m => ratR.mul (a m) (a m)

/-- nonnegative and bounded -/
structure Nb (a : Sq) : Prop where
  bd : Bd a
  nn : ∀ m, ratO.le ratR.zero (a m)

theorem nb_cm (c : Q) (hc : ratO.le ratR.zero c) (a : Sq) (h : Nb a) : Nb (cm c a) := ⟨bd_mul _ _ (bd_const c) h.bd, fun m => ratO.mul_nonneg _ _ hc (h.nn m)⟩

theorem nb_sq (a : Sq) (h : Nb a) : Nb (sq a) := ⟨bd_mul _ _ h.bd h.bd, fun _ => SphPos.sq0 _⟩

theorem cm_le (c : Q) (hc : ratO.le ratR.zero c) (a b : Sq) (h : Le a b) : Le (cm c a) (cm c b) := le_mul a b (fun _ => c) (bd_const c) (fun _ => hc) h

theorem cm_mono (c c' : Q) (h : ratO.le c c') (a : Sq) (ha : Nb a) : Le (cm c a) (cm c' a) := le_of _ _ (fun m => by
  apply UVRec.of_sub ratR ratO
  refine ratO.le_trans _ _ _ (ratO.mul_nonneg _ _ (UVRec.to_sub ratR ratO _ _ h) (ha.nn m)) (R2aAbs.leq ratR ratO _ _ ?_)
  unfold cm
  lib_ring)

theorem cm_cm (c c' : Q) (a : Sq) (m : Nat) : cm c (cm c' a) m = cm (ratR.mul c c') a m := by
  unfold cm
  lib_ring

theorem sq_cm (c : Q) (a : Sq) (m : Nat) : sq (cm c a) m = cm (ratR.mul c c) (sq a) m := by
  show ratR.mul (ratR.mul c (a m)) (ratR.mul c (a m)) = ratR.mul (ratR.mul c c) (ratR.mul (a m) (a m))
  lib_ring

theorem sq_le (a b : Sq) (ha : Nb a) (hb : Nb b) (h : Le a b) : Le (sq a) (sq b) := sq_mono a b ha.bd hb.bd (le_of _ _ ha.nn) h

theorem cm_cancel (c : Q) (hc : Pos ratR ratO c) (a b : Sq) (h : Le (cm c a) (cm c b)) : Le a b := le_cancel a b (fun _ => c) c hc (fun _ => ratO.le_refl c) h

/-- the loss after one doubling, with the constant g ≥ 2 / (2 − d²) -/
theorem gain (A B : Sq) (hA : Nb A) (d g : Q) (g0 : ratO.le ratR.zero g) (h2 : ratO.le (ratR.add ratR.one ratR.one) (ratR.mul g (ratR.add (ratR.add ratR.one ratR.one) (ratR.neg (ratR.mul d d)))))
    (h : Le (fun m => ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (A m) (A m))) (fun m => ratR.add (ratR.mul (ratR.add ratR.one ratR.one) (B m)) (ratR.mul (ratR.mul d d) (ratR.mul (A m) (A m))))) :
    Le (sq A) (cm g B) := by
  have a := le_add _ _ _ _ h (le_ref (fun m => ratR.mul (ratR.neg (ratR.mul d d)) (ratR.mul (A m) (A m))))
  have b : Le (cm (ratR.add (ratR.add ratR.one ratR.one) (ratR.neg (ratR.mul d d))) (sq A)) (cm (ratR.add ratR.one ratR.one) B) := by
    refine le_cg _ _ _ _ (fun m => ?_) (fun m => ?_) a
    · unfold cm sq
      lib_ring
    · unfold cm
      lib_ring
  refine cm_cancel (ratR.add ratR.one ratR.one) LimLe.two_pos _ _ (le_tran _ _ _ (cm_mono _ _ h2 _ (nb_sq A hA)) (le_cg _ _ _ _ (fun m => ?_) (fun m => ?_) (cm_le g g0 _ _ b)))
  · unfold cm
    lib_ring
  · unfold cm
    lib_ring

/-- the ratio of two partition functions whose flux does not pass through the time -/
theorem side_st (A A2 W W2 : Sq) (hA : Nb A) (hW : Nb W) (hA2 : Nb A2) (u u' γ : Q) (u0 : ratO.le ratR.zero u) (γ0 : Pos ratR ratO γ) (hc : ratO.le (ratR.mul γ u') (ratR.mul u u))
    (h1 : Le (cm u A) W) (h2 : Le (sq W) (cm γ W2)) (h3 : Le A2 (sq A)) : Le (cm u' A2) W2 := by
  have a := sq_le _ _ (nb_cm u u0 A hA) hW h1
  have b := cm_le (ratR.mul u u) (SphPos.sq0 u) _ _ h3
  have c := le_tran _ _ _ (cm_mono _ _ hc A2 hA2) (le_tran _ _ _ b (le_tran _ _ _ (le_eq _ _ (fun m => (sq_cm u A m).symm)) (le_tran _ _ _ a h2)))
  exact cm_cancel γ γ0 _ _ (le_tran _ _ _ (le_eq _ _ (cm_cm γ u' A2)) c)

/-- the ratio with and without the flux through the time -/
theorem time_st (A A2 C C2 : Sq) (hA : Nb A) (hA2 : Nb A2) (hC : Bd C) (u u' g : Q) (_ : ratO.le ratR.zero g) (u1 : ratO.le u ratR.one)
    (hc : ratO.le (ratR.add (ratR.mul (ratR.add ratR.one ratR.one) u') (ratR.mul g (ratR.mul (ratR.add ratR.one (ratR.neg u)) (ratR.add ratR.one (ratR.neg u))))) (ratR.add ratR.one ratR.one))
    (h1 : Le (cm u A) C) (hy : Le (fun _ => ratR.zero) (fun m => ratR.add (A m) (ratR.mul (ratR.neg ratR.one) (C m)))) (h2 : Le (sq A) (cm g A2))
    (h3 : Le (fun m => ratR.add (ratR.add (A2 m) (ratR.mul (ratR.neg ratR.one) (C2 m))) (ratR.add (A2 m) (ratR.mul (ratR.neg ratR.one) (C2 m))))
      (fun m => ratR.mul (ratR.add (A m) (ratR.mul (ratR.neg ratR.one) (C m))) (ratR.add (A m) (ratR.mul (ratR.neg ratR.one) (C m))))) : Le (cm u' A2) C2 := by
  have e0 : ratO.le ratR.zero (ratR.add ratR.one (ratR.neg u)) := UVRec.to_sub ratR ratO _ _ u1
  have y : Le (fun m => ratR.add (A m) (ratR.mul (ratR.neg ratR.one) (C m))) (cm (ratR.add ratR.one (ratR.neg u)) A) := by
    have a := le_add _ _ _ _ h1 (le_ref (fun m => ratR.add (cm (ratR.add ratR.one (ratR.neg u)) A m) (ratR.mul (ratR.neg ratR.one) (C m))))
    refine le_cg _ _ _ _ (fun m => ?_) (fun m => ?_) a
    · unfold cm
      lib_ring
    · unfold cm
      lib_ring
  have s := sq_mono _ _ (bd_add _ _ hA.bd (bd_mul _ _ (bd_const _) hC)) (nb_cm _ e0 A hA).bd hy y
  have t := cm_le _ (SphPos.sq0 (ratR.add ratR.one (ratR.neg u))) _ _ h2
  have k := le_tran _ _ _ h3 (le_tran _ _ _ s (le_tran _ _ _ (le_eq _ _ (fun m => sq_cm (ratR.add ratR.one (ratR.neg u)) A m)) t))
  have z := cm_mono _ _ hc A2 hA2
  have w := le_add _ _ _ _ (le_add _ _ _ _ k z) (le_ref (fun m => ratR.add (cm (ratR.add ratR.one ratR.one) C2 m)
    (ratR.neg (ratR.add (cm (ratR.add ratR.one ratR.one) A2 m) (cm (ratR.mul g (ratR.mul (ratR.add ratR.one (ratR.neg u)) (ratR.add ratR.one (ratR.neg u)))) A2 m)))))
  refine cm_cancel (ratR.add ratR.one ratR.one) LimLe.two_pos _ _ (le_cg _ _ _ _ (fun m => ?_) (fun m => ?_) w)
  · unfold cm
    lib_ring
  · unfold cm
    lib_ring

/-! ## the boxes -/

/-- the side 4 (r + 1) and its half -/
def sd (r : Nat) : Nat := dd (dd r) + 1
def hd (r : Nat) : Nat := dd r + 1

theorem sd_big (r : Nat) : 1 < sd r := Nat.succ_lt_succ (Nat.succ_pos _)
theorem hd_big (r : Nat) : 1 < hd r := Nat.succ_lt_succ (Nat.succ_pos _)
/-- the half of the doubled side is the side -/
theorem hd_dd (r : Nat) : hd (dd r) = sd r := rfl

def bb (r : St) : St := (sd r.1, sd r.2.1, sd r.2.2.1, sd r.2.2.2)

abbrev F0 : List (Nat × Nat) := []
abbrev Fp : List (Nat × Nat) := [(1, 2)]
abbrev Fq : List (Nat × Nat) := [(0, 3)]
abbrev F2 : List (Nat × Nat) := [(1, 2), (0, 3)]

theorem pf_nb (s : St) (hs : Big s) (F : List (Nat × Nat)) (β : Q) (hβ : ratO.le ratR.zero β) : Nb (PF s F β) := by
  refine ⟨zn_bd s _ (fun z p => ?_) β hβ, fun m => nn_ge _ (zn_low s hs _ β m)⟩
  unfold TwistBox.sg
  cases (TwistBox.inF p F && (Nat.beq (TwistBox.co z p.1) 0 && Nat.beq (TwistBox.co z p.2) 0)) with
  | true => exact ab_neg _ _ (ab_self _ one_nn)
  | false => exact ab_self _ one_nn

/-- **the state of a box** -/
structure Sta (g : Q) (r : St) (c u : Q × Q × Q × Q) : Prop where
  l0 : Le (sq (PF (hd r.1, sd r.2.1, sd r.2.2.1, sd r.2.2.2) F0 (b2 g))) (cm c.1 (PF (bb r) F0 (b2 g)))
  l1 : Le (sq (PF (sd r.1, hd r.2.1, sd r.2.2.1, sd r.2.2.2) F0 (b2 g))) (cm c.2.1 (PF (bb r) F0 (b2 g)))
  l2 : Le (sq (PF (sd r.1, sd r.2.1, hd r.2.2.1, sd r.2.2.2) F0 (b2 g))) (cm c.2.2.1 (PF (bb r) F0 (b2 g)))
  l3 : Le (sq (PF (sd r.1, sd r.2.1, sd r.2.2.1, hd r.2.2.2) F0 (b2 g))) (cm c.2.2.2 (PF (bb r) F0 (b2 g)))
  rp : Le (cm u.1 (PF (bb r) F0 (b2 g))) (PF (bb r) Fp (b2 g))
  rq : Le (cm u.2.1 (PF (bb r) F0 (b2 g))) (PF (bb r) Fq (b2 g))
  sp : Le (cm u.2.2.1 (PF (bb r) Fp (b2 g))) (PF (bb r) F2 (b2 g))
  sq : Le (cm u.2.2.2 (PF (bb r) Fq (b2 g))) (PF (bb r) F2 (b2 g))

section
attribute [local irreducible] sd hd

theorem xl {F G : List (Nat × Nat)} {s w s' w' : St} {β c : Q} (e : ∀ m, PF s F β m = PF w G β m) (e' : ∀ m, PF s' F β m = PF w' G β m) (h : Le (sq (PF s F β)) (cm c (PF s' F β))) :
    Le (sq (PF w G β)) (cm c (PF w' G β)) := le_cg _ _ _ _ (fun m => congrArg (fun t => ratR.mul t t) (e m)) (fun m => congrArg (ratR.mul c) (e' m)) h

theorem xr {F G F' G' : List (Nat × Nat)} {s w : St} {β c : Q} (e : ∀ m, PF s F β m = PF w G β m) (e' : ∀ m, PF s F' β m = PF w G' β m) (h : Le (cm c (PF s F β)) (PF s F' β)) :
    Le (cm c (PF w G β)) (PF w G' β) := le_cg _ _ _ _ (fun m => congrArg (ratR.mul c) (e m)) e' h

/-- the exchange of the sides and planes -/
theorem ex_a (g : Q) (r : St) (c u : Q × Q × Q × Q) (h : Sta g r c u) : Sta g (wA r) (c.2.1, c.1, c.2.2.2, c.2.2.1) (u.2.1, u.1, u.2.2.2, u.2.2.1) := by
  have z := swA_0 (bb r) (b2 g)
  have p := swA_p (bb r) (b2 g)
  have q := swA_q (bb r) (b2 g)
  have t := swA_2 (bb r) (b2 g)
  exact {
    l0 := xl (swA_0 (sd r.1, hd r.2.1, sd r.2.2.1, sd r.2.2.2) (b2 g)) z h.l1
    l1 := xl (swA_0 (hd r.1, sd r.2.1, sd r.2.2.1, sd r.2.2.2) (b2 g)) z h.l0
    l2 := xl (swA_0 (sd r.1, sd r.2.1, sd r.2.2.1, hd r.2.2.2) (b2 g)) z h.l3
    l3 := xl (swA_0 (sd r.1, sd r.2.1, hd r.2.2.1, sd r.2.2.2) (b2 g)) z h.l2
    rp := xr z q h.rq
    rq := xr z p h.rp
    sp := xr q t h.sq
    sq := xr p t h.sp }

theorem ex_b (g : Q) (r : St) (c u : Q × Q × Q × Q) (h : Sta g r c u) : Sta g (wB r) (c.2.2.1, c.2.2.2, c.1, c.2.1) (u.2.1, u.1, u.2.2.2, u.2.2.1) := by
  have z := swB_0 (bb r) (b2 g)
  have p := swB_p (bb r) (b2 g)
  have q := swB_q (bb r) (b2 g)
  have t := swB_2 (bb r) (b2 g)
  exact {
    l0 := xl (swB_0 (sd r.1, sd r.2.1, hd r.2.2.1, sd r.2.2.2) (b2 g)) z h.l2
    l1 := xl (swB_0 (sd r.1, sd r.2.1, sd r.2.2.1, hd r.2.2.2) (b2 g)) z h.l3
    l2 := xl (swB_0 (hd r.1, sd r.2.1, sd r.2.2.1, sd r.2.2.2) (b2 g)) z h.l0
    l3 := xl (swB_0 (sd r.1, hd r.2.1, sd r.2.2.1, sd r.2.2.2) (b2 g)) z h.l1
    rp := xr z q h.rq
    rq := xr z p h.rp
    sp := xr q t h.sq
    sq := xr p t h.sp }

end

/-! ## the flux lowers the partition function -/

section
variable (L : Tr) (g : Q) (σ : Tr → Nat × Nat → Q) (hg : ratO.le ratR.zero g) (hσ : ∀ z p, ab ratR ratO (σ z p) ratR.one)

include hg hσ in
theorem ya_nn (r : Nat) : Le (fun _ => ratR.zero) (Ya L g σ r) := by
  refine le_tr (fun _ => ratR.zero) (yt L g σ r) _ _ (fun m => ?_) (eq_ref _) (yt_cl L g σ hg hσ r)
  exact ratO.mul_nonneg _ _ (pr_pos _ (cf_pos (od m)) _).1
    (y_nn (Sl L) (Vm L g σ m) (Um L g σ m) (vsy L g σ m) (uk_sy _ _ (ef_su L) _ (vsy L g σ m) (vinv L g σ m)) (uk_uu _ _ (ef_su L) _ (vinv L g σ m)) (uk_uv _ _ (ef_su L) _ (vinv L g σ m)) r)

include hg hσ in
theorem cn_le (r : Nat) : Le (Cn L g σ (dd r)) (An L g σ (dd r)) := by
  have a := le_add _ _ _ _ (ya_nn L g σ hg hσ r) (le_ref (Cn L g σ (dd r)))
  refine le_cg _ _ _ _ (fun m => ?_) (fun m => ?_) a
  · lib_ring
  · show ratR.add (ratR.add (An L g σ (dd r) m) (ratR.mul (ratR.neg ratR.one) (Cn L g σ (dd r) m))) (Cn L g σ (dd r) m) = An L g σ (dd r) m
    lib_ring

end

theorem pq_le (g : Q) (hg : ratO.le ratR.zero g) (L : Tr) (r : Nat) : Le (PF (bx L (dd r)) Fq (b2 g)) (PF (bx L (dd r)) F0 (b2 g)) :=
  le_cg _ _ _ _ (fun m => pn_q m L (dd r) g) (fun m => pn_0 m L (dd r) g) (cn_le L g s0 hg s0_ab r)

/-- the flux (1, 2), read with the side 2 as time -/
theorem pp_le (g : Q) (hg : ratO.le ratR.zero g) (a b d r : Nat) : Le (PF (a, b, hd r, d) Fp (b2 g)) (PF (a, b, hd r, d) F0 (b2 g)) :=
  le_cg _ _ _ _ (fun m => (swA_p (a, b, hd r, d) _ m).symm) (fun m => (swA_0 (a, b, hd r, d) _ m).symm) (pq_le g hg (b, a, d) r)

/-! ## the side 3 as time -/

/-- the conditions on the constants: g1 and g2 bound the losses of Z and Zp after the doubling -/
structure Cond (c u c' u' : Q × Q × Q × Q) (g1 g2 k : Q) : Prop where
  c0 : ratO.le ratR.zero c.1 ∧ ratO.le ratR.zero c.2.1 ∧ ratO.le ratR.zero c.2.2.1 ∧ ratO.le ratR.zero c.2.2.2
  g0 : ratO.le ratR.zero g1
  gp : Pos ratR ratO g2
  k0 : ratO.le ratR.zero k
  ku : ratO.le ratR.one (ratR.mul k u.1)
  u0 : ratO.le ratR.zero u.1
  u1 : ratO.le u.2.1 ratR.one ∧ ratO.le u.2.2.1 ratR.one
  v0 : ratO.le ratR.zero u'.2.2.1
  v1 : ratO.le ratR.zero (ratR.mul u'.2.2.1 u'.1)
  h1 : ratO.le (ratR.add ratR.one ratR.one) (ratR.mul g1 (ratR.add (ratR.add ratR.one ratR.one) (ratR.neg (ratR.mul (ratR.add c.2.2.2 (ratR.neg ratR.one)) (ratR.add c.2.2.2 (ratR.neg ratR.one))))))
  h2 : ratO.le (ratR.add ratR.one ratR.one) (ratR.mul g2 (ratR.add (ratR.add ratR.one ratR.one) (ratR.neg (ratR.mul (ratR.add (ratR.mul c.2.2.2 k) (ratR.neg ratR.one)) (ratR.add (ratR.mul c.2.2.2 k) (ratR.neg ratR.one))))))
  e0 : ratO.le (ratR.mul (ratR.mul c.1 c.1) g1) c'.1
  e1 : ratO.le (ratR.mul (ratR.mul c.2.1 c.2.1) g1) c'.2.1
  e2 : ratO.le (ratR.mul (ratR.mul c.2.2.1 c.2.2.1) g1) c'.2.2.1
  e3 : ratO.le g1 c'.2.2.2
  f1 : ratO.le (ratR.mul g2 u'.1) (ratR.mul u.1 u.1)
  f2 : ratO.le (ratR.add (ratR.mul (ratR.add ratR.one ratR.one) u'.2.1) (ratR.mul g1 (ratR.mul (ratR.add ratR.one (ratR.neg u.2.1)) (ratR.add ratR.one (ratR.neg u.2.1))))) (ratR.add ratR.one ratR.one)
  f3 : ratO.le (ratR.add (ratR.mul (ratR.add ratR.one ratR.one) u'.2.2.1) (ratR.mul g2 (ratR.mul (ratR.add ratR.one (ratR.neg u.2.2.1)) (ratR.add ratR.one (ratR.neg u.2.2.1))))) (ratR.add ratR.one ratR.one)
  f4 : ratO.le u'.2.2.2 (ratR.mul u'.2.2.1 u'.1)

/-- the loss in another direction: H the box with that side halved -/
theorem other (H H2 A A2 : Sq) (_ : Nb H) (hH2 : Nb H2) (hA : Nb A) (hA2 : Nb A2) (c c' g : Q) (c0 : ratO.le ratR.zero c) (hc : ratO.le (ratR.mul (ratR.mul c c) g) c')
    (h1 : Le (sq H) (cm c A)) (h2 : Le H2 (sq H)) (h3 : Le (sq A) (cm g A2)) : Le (sq H2) (cm c' A2) := by
  have a := sq_le _ _ hH2 (nb_cm c c0 A hA) (le_tran _ _ _ h2 h1)
  have b := cm_le _ (SphPos.sq0 c) _ _ h3
  exact le_tran _ _ _ a (le_tran _ _ _ (le_eq _ _ (sq_cm c A)) (le_tran _ _ _ b (le_tran _ _ _ (le_eq _ _ (cm_cm _ g A2)) (cm_mono _ _ hc A2 hA2))))

variable (g : Q) (hg : ratO.le ratR.zero g)

include hg in
/-- doubling the side 3 without flux through the time -/
theorem dbl0 (L : Tr) (n : Nat) : Le (PF (bx L (dd (dd n))) F0 (b2 g)) (sq (PF (bx L (dd n)) F0 (b2 g))) :=
  le_cg _ _ _ _ (fun m => pn_0 m L _ g) (fun m => congrArg (fun t => ratR.mul t t) (pn_0 m L _ g)) (an_dbl L g s0 hg s0_ab n)

include hg in
/-- **one doubling of the side 3** -/
theorem step3 (r : St) (c u c' u' : Q × Q × Q × Q) (g1 g2 k : Q) (h : Sta g r c u) (q : Cond c u c' u' g1 g2 k) : Sta g (r.1, r.2.1, r.2.2.1, dd r.2.2.2) c' u' := by
  obtain ⟨a, b, d, t⟩ := r
  obtain ⟨c0, c1, c2, c3⟩ := c
  obtain ⟨u1, u2, u3, u4⟩ := u
  obtain ⟨c0', c1', c2', c3'⟩ := c'
  obtain ⟨u1', u2', u3', u4'⟩ := u'
  have hβ := b2_nn g hg
  have B : ∀ (s : St) (_ : Big s) (F : List (Nat × Nat)), Nb (PF s F (b2 g)) := fun s hs F => pf_nb s hs F (b2 g) hβ
  have L1 : Big (bb (a, b, d, t)) := ⟨sd_big a, sd_big b, sd_big d, sd_big t⟩
  have L2 : Big (bb (a, b, d, dd t)) := ⟨sd_big a, sd_big b, sd_big d, sd_big (dd t)⟩
  have Lh : Big (sd a, sd b, sd d, hd t) := ⟨sd_big a, sd_big b, sd_big d, hd_big t⟩
  have pn : ∀ n m, An (sd a, sd b, sd d) g s0 n m = PF (sd a, sd b, sd d, n + 1) F0 (b2 g) m := fun n m => pn_0 m (sd a, sd b, sd d) n g
  have pp : ∀ n m, An (sd a, sd b, sd d) g s12 n m = PF (sd a, sd b, sd d, n + 1) Fp (b2 g) m := fun n m => pn_p m (sd a, sd b, sd d) n g
  have pq : ∀ n m, Cn (sd a, sd b, sd d) g s0 n m = PF (sd a, sd b, sd d, n + 1) Fq (b2 g) m := fun n m => pn_q m (sd a, sd b, sd d) n g
  have p2 : ∀ n m, Cn (sd a, sd b, sd d) g s12 n m = PF (sd a, sd b, sd d, n + 1) F2 (b2 g) m := fun n m => pn_2 m (sd a, sd b, sd d) n g
  -- the loss of Z
  have lz : Loss (sd a, sd b, sd d) g s0 (ratR.add ratR.one (ratR.add c3 (ratR.neg ratR.one))) t :=
    le_cg _ _ _ _ (fun m => congrArg (fun x => ratR.mul x x) (pn (dd t) m).symm) (fun m => by
      show ratR.mul c3 (PF (sd a, sd b, sd d, dd (dd t) + 1) F0 (b2 g) m) = _
      rw [pn (dd (dd t)) m]
      lib_ring) h.l3
  have G1 : Le (sq (PF (bb (a, b, d, t)) F0 (b2 g))) (cm g1 (PF (bb (a, b, d, dd t)) F0 (b2 g))) :=
    gain _ _ (B _ L1 _) _ g1 q.g0 q.h1 (le_cg _ _ _ _ (fun m => by rw [pn]; rfl) (fun m => by rw [pn, pn]; rfl) (loss_sq (sd a, sd b, sd d) g s0 hg s0_ab _ t lz))
  -- the loss of Zp, from Zp ≤ Z at the half and Z ≤ k Zp
  have hp : Le (PF (sd a, sd b, sd d, hd t) Fp (b2 g)) (PF (sd a, sd b, sd d, hd t) F0 (b2 g)) := pp_le g hg (sd a) (sd b) (hd t) (dd d)
  have kz : Le (PF (bb (a, b, d, t)) F0 (b2 g)) (cm k (PF (bb (a, b, d, t)) Fp (b2 g))) := by
    have x := cm_le k q.k0 _ _ h.rp
    refine le_tran _ _ _ (le_eq _ (cm ratR.one (PF (bb (a, b, d, t)) F0 (b2 g))) (fun m => ?_)) (le_tran _ _ _ (cm_mono _ _ q.ku _ (B _ L1 _)) (le_tran _ _ _ (le_eq _ _ (fun m => (cm_cm k u1 _ m).symm)) x))
    unfold cm
    lib_ring
  have lp' : Le (sq (PF (sd a, sd b, sd d, hd t) Fp (b2 g))) (cm (ratR.mul c3 k) (PF (bb (a, b, d, t)) Fp (b2 g))) :=
    le_tran _ _ _ (sq_le _ _ (B _ Lh _) (B _ Lh _) hp) (le_tran _ _ _ h.l3 (le_tran _ _ _ (cm_le c3 q.c0.2.2.2 _ _ kz) (le_eq _ _ (cm_cm c3 k _))))
  have lp : Loss (sd a, sd b, sd d) g s12 (ratR.add ratR.one (ratR.add (ratR.mul c3 k) (ratR.neg ratR.one))) t :=
    le_cg _ _ _ _ (fun m => congrArg (fun x => ratR.mul x x) (pp (dd t) m).symm) (fun m => by
      show ratR.mul (ratR.mul c3 k) (PF (sd a, sd b, sd d, dd (dd t) + 1) Fp (b2 g) m) = _
      rw [pp (dd (dd t)) m]
      lib_ring) lp'
  have G2 : Le (sq (PF (bb (a, b, d, t)) Fp (b2 g))) (cm g2 (PF (bb (a, b, d, dd t)) Fp (b2 g))) :=
    gain _ _ (B _ L1 _) _ g2 q.gp.1 q.h2 (le_cg _ _ _ _ (fun m => by rw [pp]; rfl) (fun m => by rw [pp, pp]; rfl) (loss_sq (sd a, sd b, sd d) g s12 hg s12_ab _ t lp))
  have D0 : Le (PF (bb (a, b, d, dd t)) F0 (b2 g)) (sq (PF (bb (a, b, d, t)) F0 (b2 g))) := dbl0 g hg (sd a, sd b, sd d) (dd t)
  have Rp : Le (cm u1' (PF (bb (a, b, d, dd t)) F0 (b2 g))) (PF (bb (a, b, d, dd t)) Fp (b2 g)) :=
    side_st _ _ _ _ (B _ L1 _) (B _ L1 _) (B _ L2 _) u1 u1' g2 q.u0 q.gp q.f1 h.rp G2 D0
  have Rq : Le (cm u2' (PF (bb (a, b, d, dd t)) F0 (b2 g))) (PF (bb (a, b, d, dd t)) Fq (b2 g)) :=
    time_st _ _ _ _ (B _ L1 _) (B _ L2 _) (B _ L1 _).bd u2 u2' g1 q.g0 q.u1.1 q.f2 h.rq
      (le_cg _ _ _ _ (fun _ => rfl) (fun m => by unfold Ya; rw [pn, pq]; rfl) (ya_nn (sd a, sd b, sd d) g s0 hg s0_ab (dd t))) G1
      (le_cg _ _ _ _ (fun m => by unfold Ya; rw [pn, pq]; rfl) (fun m => by unfold Ya; rw [pn, pq]; rfl) (ya_dbl (sd a, sd b, sd d) g s0 hg s0_ab (dd t)))
  have Sp : Le (cm u3' (PF (bb (a, b, d, dd t)) Fp (b2 g))) (PF (bb (a, b, d, dd t)) F2 (b2 g)) :=
    time_st _ _ _ _ (B _ L1 _) (B _ L2 _) (B _ L1 _).bd u3 u3' g2 q.gp.1 q.u1.2 q.f3 h.sp
      (le_cg _ _ _ _ (fun _ => rfl) (fun m => by unfold Ya; rw [pp, p2]; rfl) (ya_nn (sd a, sd b, sd d) g s12 hg s12_ab (dd t))) G2
      (le_cg _ _ _ _ (fun m => by unfold Ya; rw [pp, p2]; rfl) (fun m => by unfold Ya; rw [pp, p2]; rfl) (ya_dbl (sd a, sd b, sd d) g s12 hg s12_ab (dd t)))
  have Qz : Le (PF (bb (a, b, d, dd t)) Fq (b2 g)) (PF (bb (a, b, d, dd t)) F0 (b2 g)) := pq_le g hg (sd a, sd b, sd d) (dd (dd t))
  refine ⟨?_, ?_, ?_, ?_, Rp, Rq, Sp, ?_⟩
  · exact other _ _ _ _ (B (hd a, sd b, sd d, sd t) ⟨hd_big a, sd_big b, sd_big d, sd_big t⟩ _) (B (hd a, sd b, sd d, sd (dd t)) ⟨hd_big a, sd_big b, sd_big d, sd_big (dd t)⟩ _) (B _ L1 _) (B _ L2 _)
      c0 c0' g1 q.c0.1 q.e0 h.l0 (dbl0 g hg (hd a, sd b, sd d) (dd t)) G1
  · exact other _ _ _ _ (B (sd a, hd b, sd d, sd t) ⟨sd_big a, hd_big b, sd_big d, sd_big t⟩ _) (B (sd a, hd b, sd d, sd (dd t)) ⟨sd_big a, hd_big b, sd_big d, sd_big (dd t)⟩ _) (B _ L1 _) (B _ L2 _)
      c1 c1' g1 q.c0.2.1 q.e1 h.l1 (dbl0 g hg (sd a, hd b, sd d) (dd t)) G1
  · exact other _ _ _ _ (B (sd a, sd b, hd d, sd t) ⟨sd_big a, sd_big b, hd_big d, sd_big t⟩ _) (B (sd a, sd b, hd d, sd (dd t)) ⟨sd_big a, sd_big b, hd_big d, sd_big (dd t)⟩ _) (B _ L1 _) (B _ L2 _)
      c2 c2' g1 q.c0.2.2.1 q.e2 h.l2 (dbl0 g hg (sd a, sd b, hd d) (dd t)) G1
  · exact le_tran _ _ _ G1 (cm_mono _ _ q.e3 _ (B _ L2 _))
  · refine le_tran _ _ _ (cm_mono _ _ q.f4 _ (B _ L2 _)) (le_tran _ _ _ (cm_le _ q.v1 _ _ Qz) (le_tran _ _ _ (le_eq _ _ (fun m => (cm_cm u3' u1' _ m).symm)) (le_tran _ _ _ (cm_le u3' q.v0 _ _ Rp) Sp)))

end ClosedStep

#print axioms ClosedStep.gain
#print axioms ClosedStep.side_st
#print axioms ClosedStep.time_st
#print axioms ClosedStep.ex_a
#print axioms ClosedStep.ex_b
#print axioms ClosedStep.pp_le
#print axioms ClosedStep.step3
