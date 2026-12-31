/-
  ym/PlaqAny — T45, CL1-b3 (Band0, the change of the loss in β, step 47m-17l14s): the moments of all plaquettes and of products of different plaquettes.
    qd_sh    the insertion of a product of defects in the periodic box does not change under the shift by one site
    site     **the bound of the m-th moment of ym/PlaqSix holds for the plaquette at every site and in every plane**
    dom      a product of numbers ≥ 0 is at most the sum of their powers
    prod     **(β^m / m!) ⟨Π of the defects of a list of m plaquettes⟩ ≤ m ((κ + 1)²)^16 Z in the limit**, for every list of m ≥ 1 plaquettes, repetitions allowed
  The sides of the box are powers of two and at least 2; κ ≥ 96 β.  The constants do not depend on the box or on the places of the plaquettes.
  BandPlaq.PlaqB, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.PlaqSix
import ym.ObsShift

namespace PlaqAny

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP HaarGenI SphPos IntPos LinkOut SlabInt PermLink SliceKer SliceTwist LatKer Recode BoxKer StepAct Unroll TimeLay TrunProd TrBox TrFlux LimLe GSeq BoxIter
open TwistGap UnitAct IntStar
open TwistBox (St inc inc_lt rg rg_lt pls YL)
open RadMom (ab ab_add)
open ExpProdE (prodR sumR expR)
open LinkIntegral (pwR)
open ExpRat (cfQ)
open SU2Char (cN)
open GBox (nx InS nG ix C4 ccast Act pl pt act_ext lq_eq zg_val Lg)
open PlaqMean (lk re4_cg em ec)
open YMChain (Pos)
open BoxDbl (b2 Vm)
open StepIns (tw tw_val)
open TrIns (int_w cf_st pw_ab sum_ab p3 p6)
open TimeIns (tz tz_lt step_box p_mem pr_xt cat3 fe_no tr_rt)
open MultiIns (kg kg_dom Pc kq_ins)
open OpPow (Dom)
open UVRec (to_sub of_cert nn_add)
open LinkIntegral (pwR)
open FluxSwap (s0 s0_ab)
open ObsSwap (Oz OkS oks_tl)
open ObsShift (tl tl_ok)
open DefSwap (vD vd_nn qd qd_val df1)
open ChessEvn (qe qe_val qe_cl)
open ChessTop (cc)
open PlaqMom (bd_c)
open PlaqSix (Sd Mm six)
open PlaqMean (Fl cS re4_cg act_sh pt_sh)
open GridLst
open GBox (nx_in)
open GBox (ix_lt)

/-! ## shifts -/

theorem vd_sh (s : St) (σ : St → Nat × Nat → Q) (hσ : Fl s σ) (u u' : St → Nat → H4 Q) (i : Nat) (hi : i < 4) (h : ∀ y μ, InS s y → μ < 4 → u' y μ = u (nx s y i) μ) :
    ∀ w : Oz, OkS s w → vD s σ u' w = vD s σ u (tl s i w)
  | [], _ => rfl
  | e :: w, hw => by
    have h1 := hw e (List.Mem.head _)
    have b := TwistBox.pls_lt e.2 h1.2
    have a : pt s σ ratR.one u' e.1 e.2 = pt s σ ratR.one u (nx s e.1 i) e.2 := by
      refine Eq.trans ?_ (pt_sh s σ hσ ratR.one u e.1 e.2 h1.2 i hi)
      exact congrArg (ratR.mul (ratR.mul ratR.one (σ e.1 e.2))) (re4_cg (h e.1 e.2.1 h1.1 b.1) (h _ e.2.2 (nx_in s e.1 h1.1 e.2.1) b.2) (h _ e.2.1 (nx_in s e.1 h1.1 e.2.2) b.1) (h e.1 e.2.2 h1.1 b.2))
    show ratR.mul (df1 _) (vD s σ u' w) = ratR.mul (df1 _) (vD s σ u (tl s i w))
    rw [a, vd_sh s σ hσ u u' i hi h w (oks_tl s e w hw)]

/-- **the shift of the box** -/
theorem qd_sh (s : St) (σ : St → Nat × Nat → Q) (hσ : Fl s σ) (β : Q) (w : Oz) (hw : OkS s w) (i : Nat) (hi : i < 4) (m : Nat) : qd s σ β (tl s i w) m = qd s σ β w m := by
  refine Recode.int_recode (GBox.C4 s) (cS s i) _ _ (fun c c' hc hc' uc uc' h => ?_)
  rw [qd_val s σ β m _ (tl_ok s i w hw) c hc uc, qd_val s σ β m w hw c' hc' uc']
  have e : ∀ y μ, InS s y → μ < 4 → lq c' (ix s y μ) = lq c (ix s (nx s y i) μ) := fun y μ hy hμ =>
    GBox.lq_eq c c' _ _ (by
      rw [hc]
      exact ix_lt s _ _ (nx_in s y hy i) hμ) (by
      rw [hc']
      exact ix_lt s _ _ hy hμ) (h (y, μ) ⟨hy, hμ⟩).symm
  have a1 : Act s σ β (fun z μ => lq c' (ix s z μ)) = Act s σ β (fun z μ => lq c (ix s z μ)) :=
    (act_ext s σ β _ (fun y μ => lq c (ix s (nx s y i) μ)) e).trans (act_sh s σ hσ β (fun z μ => lq c (ix s z μ)) i hi)
  rw [a1, vd_sh s σ hσ (fun z μ => lq c (ix s z μ)) (fun z μ => lq c' (ix s z μ)) i hi e w hw]

/-! ## every site -/

theorem ok_rep (s : St) (e : St × (Nat × Nat)) (h : InS s e.1 ∧ e.2 ∈ pls) : ∀ m, OkS s (rep e m)
  | 0 => fun _ h => nomatch h
  | m + 1 => fun a ha => by
    cases ha with
    | head => exact h
    | tail _ h' => exact ok_rep s e h m a h'

theorem tl_rep (s : St) (i : Nat) (z : St) (p : Nat × Nat) : ∀ m, tl s i (rep (z, p) m) = rep (nx s z i, p) m
  | 0 => rfl
  | m + 1 => congrArg (List.cons (nx s z i, p)) (tl_rep s i z p m)

section
variable (g : Q) (s : St) (p : Nat × Nat) (hp : p ∈ pls) (m q : Nat)

/-- the value at a site -/
def V (z : St) : Q := Dq g s (rep (z, p) m) q

include hp in
theorem v_sh (z : St) (hz : InS s z) (i : Nat) (hi : i < 4) : V g s p m q (nx s z i) = V g s p m q z := by
  have a := qd_sh s GridLst.s1 (fun _ _ _ => rfl) (b2 g) (rep (z, p) m) (ok_rep s (z, p) ⟨hz, hp⟩ m) i hi q
  rw [tl_rep] at a
  exact a

include hp in
theorem v0 (y z t : Nat) : ∀ x, InS s (x, y, z, t) → V g s p m q (x, y, z, t) = V g s p m q (0, y, z, t)
  | 0, _ => rfl
  | x + 1, h => by
    have h' : InS s (x, y, z, t) := ⟨Nat.lt_of_succ_lt h.1, h.2⟩
    have e : nx s (x, y, z, t) 0 = (x + 1, y, z, t) := congrArg (fun a => (a, y, z, t)) (BoxFlux.inc_low _ _ h.1)
    rw [← v0 y z t x h', ← v_sh g s p hp m q _ h' 0 (by decide), e]
include hp in
theorem v1 (x z t : Nat) : ∀ y, InS s (x, y, z, t) → V g s p m q (x, y, z, t) = V g s p m q (x, 0, z, t)
  | 0, _ => rfl
  | y + 1, h => by
    have h' : InS s (x, y, z, t) := ⟨h.1, Nat.lt_of_succ_lt h.2.1, h.2.2⟩
    have e : nx s (x, y, z, t) 1 = (x, y + 1, z, t) := congrArg (fun a => (x, a, z, t)) (BoxFlux.inc_low _ _ h.2.1)
    rw [← v1 x z t y h', ← v_sh g s p hp m q _ h' 1 (by decide), e]
include hp in
theorem v2 (x y t : Nat) : ∀ z, InS s (x, y, z, t) → V g s p m q (x, y, z, t) = V g s p m q (x, y, 0, t)
  | 0, _ => rfl
  | z + 1, h => by
    have h' : InS s (x, y, z, t) := ⟨h.1, h.2.1, Nat.lt_of_succ_lt h.2.2.1, h.2.2.2⟩
    have e : nx s (x, y, z, t) 2 = (x, y, z + 1, t) := congrArg (fun a => (x, y, a, t)) (BoxFlux.inc_low _ _ h.2.2.1)
    rw [← v2 x y t z h', ← v_sh g s p hp m q _ h' 2 (by decide), e]
include hp in
theorem v3 (x y z : Nat) : ∀ t, InS s (x, y, z, t) → V g s p m q (x, y, z, t) = V g s p m q (x, y, z, 0)
  | 0, _ => rfl
  | t + 1, h => by
    have h' : InS s (x, y, z, t) := ⟨h.1, h.2.1, h.2.2.1, Nat.lt_of_succ_lt h.2.2.2⟩
    have e : nx s (x, y, z, t) 3 = (x, y, z, t + 1) := congrArg (fun a => (x, y, z, a)) (BoxFlux.inc_low _ _ h.2.2.2)
    rw [← v3 x y z t h', ← v_sh g s p hp m q _ h' 3 (by decide), e]

include hp in
theorem v_org : ∀ z, InS s z → V g s p m q z = V g s p m q (0, 0, 0, 0) := fun (x, y, z, t) h => by
  have a0 : 0 < s.1 := Nat.lt_of_le_of_lt (Nat.zero_le _) h.1
  have a1 : 0 < s.2.1 := Nat.lt_of_le_of_lt (Nat.zero_le _) h.2.1
  have a2 : 0 < s.2.2.1 := Nat.lt_of_le_of_lt (Nat.zero_le _) h.2.2.1
  exact (v0 g s p hp m q y z t x h).trans ((v1 g s p hp m q 0 z t y ⟨a0, h.2⟩).trans ((v2 g s p hp m q 0 0 t z ⟨a0, a1, h.2.2⟩).trans (v3 g s p hp m q 0 0 0 t ⟨a0, a1, a2, h.2.2.2⟩)))

include hp in
/-- a grid with one site -/
theorem v_gr (x y z t : Nat) (h : InS s (x, y, z, t)) : Dq g s (gr m [x] [y] [z] [t] p) q = V g s p m q (x, y, z, t) := by
  have o : OkS s (gr m [x] [y] [z] [t] p) := ok_gr m s.1 s.2.1 s.2.2.1 s.2.2.2 [x] [y] [z] [t] p (al_rng _ 1 x h.1) (al_rng _ 1 y h.2.1) (al_rng _ 1 z h.2.2.1) (al_rng _ 1 t h.2.2.2) hp
  refine dq_eq g s _ _ o (ok_rep s _ ⟨h, hp⟩ m) (fun u => ?_) q
  show vD s GridLst.s1 u ((((rep ((x, y, z, t), p) m ++ []) ++ []) ++ []) ++ []) = _
  rw [vd_ap, vd_ap, vd_ap, vd_ap]
  show ratR.mul (ratR.mul (ratR.mul (ratR.mul _ ratR.one) ratR.one) ratR.one) ratR.one = _
  generalize vD s GridLst.s1 u (rep ((x, y, z, t), p) m) = w
  lib_ring
end

section
variable (g : Q) (m κ : Nat) (hg : ratO.le ratR.zero g) (hκ : ratO.le (ratR.mul (b2 g) (cN ratR 96)) (cN ratR κ))
  (a b c d : Nat) (ha : Sd a) (hb : Sd b) (hc : Sd c) (hd : Sd d)

/-- the constant of ym/PlaqMom -/
def Kc (κ : Nat) : Q := pwR ratR (cN ratR ((κ + 1) * (κ + 1))) 16

include hg hκ ha hb hc hd in
/-- **every plaquette of the box** -/
theorem site (z : St) (hz : InS (a + 1, b + 1, c + 1, d + 1) z) (p : Nat × Nat) (hp : p ∈ pls) :
    Le (fun q => ratR.mul (cc (b2 g) m) (Dq g (a + 1, b + 1, c + 1, d + 1) (rep (z, p) m) q)) (fun q => ratR.mul (Kc κ) (Dq g (a + 1, b + 1, c + 1, d + 1) [] q)) := by
  obtain ⟨x, y, w, t, hx, hy, hw, ht, h⟩ := six g m κ hg hκ a b c d ha hb hc hd p hp
  have hi : InS (a + 1, b + 1, c + 1, d + 1) (x, y, w, t) := ⟨hx, hy, hw, ht⟩
  refine ChessChn.le_cg _ _ _ _ h (fun q => congrArg (ratR.mul _) ?_) (fun q => rfl)
  exact (v_org g _ p hp m q z hz).trans ((v_org g _ p hp m q _ hi).symm.trans (v_gr g _ p hp m q x y w t hi).symm)
end

/-! ## products -/

theorem mx {A : Type} (f : A → Q) : ∀ (l : List A) (e : A), ∃ a, a ∈ e :: l ∧ ∀ b, b ∈ e :: l → ratO.le (f b) (f a)
  | [], e => ⟨e, List.Mem.head _, fun b hb => by
    cases hb with
    | head => exact ratO.le_refl _
    | tail _ h => exact nomatch h⟩
  | e' :: l, e => by
    obtain ⟨a, ha, h⟩ := mx f l e'
    cases ratO.le_total (f e) (f a) with
    | inl k =>
      refine ⟨a, List.Mem.tail _ ha, fun b hb => ?_⟩
      cases hb with
      | head => exact k
      | tail _ h' => exact h b h'
    | inr k =>
      refine ⟨e, List.Mem.head _, fun b hb => ?_⟩
      cases hb with
      | head => exact ratO.le_refl _
      | tail _ h' => exact ratO.le_trans _ _ _ (h b h') k

section
variable (s : St) (σ : St → Nat × Nat → Q) (hσ : ∀ z p, RadMom.ab ratR ratO (σ z p) ratR.one) (u : St → Nat → H4 Q) (hu : ∀ z μ, qn ratR (u z μ) = ratR.one)

/-- the defect -/
def dd (e : St × (Nat × Nat)) : Q := df1 (pt s σ ratR.one u e.1 e.2)

include hσ hu in
theorem dd_nn (e : St × (Nat × Nat)) : ratO.le ratR.zero (dd s σ u e) := by
  have h := vd_nn s σ hσ u hu [e]
  have k : vD s σ u [e] = dd s σ u e := by
    show ratR.mul (dd s σ u e) ratR.one = _
    generalize dd s σ u e = w
    lib_ring
  rw [k] at h
  exact h

include hσ hu in
theorem vd_pw (a : St × (Nat × Nat)) : ∀ l : Oz, (∀ b, b ∈ l → ratO.le (dd s σ u b) (dd s σ u a)) → ratO.le (vD s σ u l) (vD s σ u (rep a l.length))
  | [], _ => ratO.le_refl _
  | e :: l, h => by
    have h1 := vd_pw a l (fun b hb => h b (List.Mem.tail _ hb))
    have h2 := h e (List.Mem.head _)
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ (dd_nn s σ hσ u hu a) (to_sub ratR ratO _ _ h1)) (ratO.mul_nonneg _ _ (vd_nn s σ hσ u hu l) (to_sub ratR ratO _ _ h2))) (Eq.symm ?_)
    show _ = ratR.add (ratR.mul (dd s σ u a) (vD s σ u (rep a l.length))) (ratR.neg (ratR.mul (dd s σ u e) (vD s σ u l)))
    generalize dd s σ u a = x1
    generalize dd s σ u e = x2
    generalize vD s σ u l = x3
    generalize vD s σ u (rep a l.length) = x4
    lib_ring

include hσ hu in
/-- **the product against the powers** -/
theorem dom (e : St × (Nat × Nat)) (l : Oz) : ratO.le (vD s σ u (e :: l)) (ss (fun a => vD s σ u (rep a (l.length + 1))) (e :: l)) := by
  obtain ⟨a, ha, h⟩ := mx (dd s σ u) l e
  exact ratO.le_trans _ _ _ (vd_pw s σ hσ u hu a (e :: l) h) (GridSum.ss_in (fun a => vD s σ u (rep a (l.length + 1))) (fun a => vd_nn s σ hσ u hu _) (e :: l) a ha)
end

/-- a sum of integrands -/
def pS {A : Type} (G : A → MP) : List A → MP
  | [] => []
  | e :: l => mpAdd (G e) (pS G l)

theorem ps_ev {A : Type} (G : A → MP) (c : Cf) : ∀ l : List A, evC SU2.N (pS G l) c = ss (fun e => evC SU2.N (G e) c) l
  | [] => rfl
  | e :: l => (HaarGenE.evC_add SU2 (G e) (pS G l) c).trans (congrArg (ratR.add _) (ps_ev G c l))

theorem ps_int {A : Type} (G : A → MP) (n : Nat) : ∀ l : List A, integN SU2 haarSU2 n (pS G l) = ss (fun e => integN SU2 haarSU2 n (G e)) l
  | [] => rfl
  | e :: l => (HaarGenS.integN_app SU2 haarSU2 n (G e) (pS G l)).trans (congrArg (ratR.add _) (ps_int G n l))

theorem ss_mu {A : Type} (k : Q) (f : A → Q) : ∀ l : List A, ss (fun e => ratR.mul k (f e)) l = ratR.mul k (ss f l)
  | [] => by
    show ratR.zero = ratR.mul k ratR.zero
    lib_ring
  | e :: l => by
    show ratR.add (ratR.mul k (f e)) (ss (fun e => ratR.mul k (f e)) l) = ratR.mul k (ratR.add (f e) (ss f l))
    rw [ss_mu k f l]
    generalize ss f l = x
    generalize f e = y
    lib_ring

/-- the inequality at every even order -/
theorem qe_dom (L : Tr) (n : Nat) (g : Q) (e : St × (Nat × Nat)) (l : Oz) (hl : OkS (bx L n) (e :: l)) (q : Nat) :
    ratO.le (qe L n g s0 (e :: l) q) (ss (fun a => qe L n g s0 (rep a (l.length + 1)) q) (e :: l)) := by
  unfold qe
  rw [← ps_int]
  refine int_mono _ _ _ (fun c hc uc => ?_)
  rw [ps_ev, qe_val L n g s0 q _ hl c hc uc]
  have hs := BoxDbl.sg4_ab L s0 s0_ab (fun _ => no)
  have k := dom (bx L n) _ hs (fun z μ => lq c (ix (bx L n) z μ)) (fun _ _ => lq_un c _ uc) e l
  have w : ratO.le ratR.zero (ratR.mul (cfQ (od q)) (PolyJensen.E ratR (Act (bx L n) (sg4 L s0 (fun _ => no)) (b2 g) (fun z μ => lq c (ix (bx L n) z μ))) (od q))) :=
    ratO.mul_nonneg _ _ (ExpRat.cfQ_nn _) (ratO.le_trans _ _ _ one_nn (BoxIter.e_low _ q))
  have z := ratO.mul_nonneg _ _ w (to_sub ratR ratO _ _ k)
  have r : ss (fun a => evC SU2.N (mpMul (mpC (cfQ (od q))) (mpMul (DefSwap.pD (bx L n) (sg4 L s0 (fun _ => no)) (rep a (l.length + 1))) (Eh (YL 2 (b2 g) (Lg (bx L n) (sg4 L s0 (fun _ => no)))) (od q)))) c) (e :: l) =
      ratR.mul (ratR.mul (cfQ (od q)) (PolyJensen.E ratR (Act (bx L n) (sg4 L s0 (fun _ => no)) (b2 g) (fun z μ => lq c (ix (bx L n) z μ))) (od q)))
        (ss (fun a => vD (bx L n) (sg4 L s0 (fun _ => no)) (fun z μ => lq c (ix (bx L n) z μ)) (rep a (l.length + 1))) (e :: l)) := by
    rw [← ss_mu]
    refine LatKer.ss_ext _ _ _ (fun a ha => ?_)
    rw [qe_val L n g s0 q _ (ok_rep _ a (hl a ha) _) c hc uc]
    generalize PolyJensen.E ratR (Act (bx L n) (sg4 L s0 (fun _ => no)) (b2 g) (fun z μ => lq c (ix (bx L n) z μ))) (od q) = x1
    generalize vD (bx L n) (sg4 L s0 (fun _ => no)) (fun z μ => lq c (ix (bx L n) z μ)) (rep a (l.length + 1)) = x2
    generalize cfQ (od q) = x3
    lib_ring
  rw [r]
  refine of_cert ratR ratO _ _ _ z (Eq.symm ?_)
  generalize PolyJensen.E ratR (Act (bx L n) (sg4 L s0 (fun _ => no)) (b2 g) (fun z μ => lq c (ix (bx L n) z μ))) (od q) = x1
  generalize vD (bx L n) (sg4 L s0 (fun _ => no)) (fun z μ => lq c (ix (bx L n) z μ)) (e :: l) = x2
  generalize ss (fun a => vD (bx L n) (sg4 L s0 (fun _ => no)) (fun z μ => lq c (ix (bx L n) z μ)) (rep a (l.length + 1))) (e :: l) = x4
  generalize cfQ (od q) = x3
  lib_ring

/-- sums of limits -/
theorem le_ss {A : Type} (F : A → Sq) (G : Sq) : ∀ l : List A, (∀ a, a ∈ l → Le (F a) G) → Le (fun q => ss (fun a => F a q) l) (fun q => ratR.mul (cN ratR l.length) (G q))
  | [], _ => le_of _ _ (fun q => R2aAbs.leq ratR ratO _ _ (by
    show ratR.zero = ratR.mul ratR.zero (G q)
    lib_ring))
  | e :: l, h => ChessChn.le_cg _ _ _ _ (le_add _ _ _ _ (h e (List.Mem.head _)) (le_ss F G l (fun a ha => h a (List.Mem.tail _ ha)))) (fun q => rfl) (fun q => by
    show ratR.mul (ratR.add ratR.one (cN ratR l.length)) (G q) = ratR.add (G q) (ratR.mul (cN ratR l.length) (G q))
    generalize cN ratR l.length = x
    generalize G q = y
    lib_ring)

section
variable (g : Q) (κ : Nat) (hg : ratO.le ratR.zero g) (hκ : ratO.le (ratR.mul (b2 g) (cN ratR 96)) (cN ratR κ))
  (a b c d : Nat) (ha : Sd a) (hb : Sd b) (hc : Sd c) (hd : Sd d)

include hg hκ ha hb hc hd in
/-- **products of different plaquettes** -/
theorem prod (e : St × (Nat × Nat)) (l : Oz) (hl : OkS (a + 1, b + 1, c + 1, d + 1) (e :: l)) :
    Le (fun q => ratR.mul (cc (b2 g) (l.length + 1)) (Dq g (a + 1, b + 1, c + 1, d + 1) (e :: l) q))
      (fun q => ratR.mul (cN ratR (l.length + 1)) (ratR.mul (Kc κ) (Dq g (a + 1, b + 1, c + 1, d + 1) [] q))) := by
  have c0 : ratO.le ratR.zero (cc (b2 g) (l.length + 1)) := ratO.mul_nonneg _ _ (ExpRat.cfQ_nn _) (ExpBump.pw0 _ (BoxDbl.b2_nn g hg) _)
  have t := fun (w : Oz) (hw : OkS (bx (a + 1, b + 1, c + 1) d) w) => qe_cl (a + 1, b + 1, c + 1) d g s0 hg s0_ab w hw
  have f1 := le_mul _ _ (fun _ => cc (b2 g) (l.length + 1)) (bd_c _ c0) (fun _ => c0) (le_tran _ _ _ (eq_le _ _ (t _ hl)) (le_of _ _ (qe_dom (a + 1, b + 1, c + 1) d g e l hl)))
  have f2 := le_ss (fun x q => ratR.mul (cc (b2 g) (l.length + 1)) (qe (a + 1, b + 1, c + 1) d g s0 (rep x (l.length + 1)) q)) (fun q => ratR.mul (Kc κ) (Dq g (a + 1, b + 1, c + 1, d + 1) [] q)) (e :: l) (fun x hx => by
    have o := ok_rep _ x (hl x hx) (l.length + 1)
    have r1 := le_mul _ _ (fun _ => cc (b2 g) (l.length + 1)) (bd_c _ c0) (fun _ => c0) (eq_ge _ _ (t _ o))
    exact le_tran _ _ _ (ChessChn.le_cg _ _ _ _ r1 (fun q => rfl) (fun q => congrArg (ratR.mul _) (in_dq (a + 1, b + 1, c + 1) d g _ o q).symm))
      (site g (l.length + 1) κ hg hκ a b c d ha hb hc hd x.1 (hl x hx).1 x.2 (hl x hx).2))
  exact ChessChn.le_cg _ _ _ _ (le_tran _ _ _ (ChessChn.le_cg _ _ _ _ f1 (fun q => rfl) (fun q => ss_mu _ _ _)) f2) (fun q => congrArg (ratR.mul _) (in_dq (a + 1, b + 1, c + 1) d g _ hl q).symm) (fun q => rfl)
end

end PlaqAny
#print axioms PlaqAny.vd_sh
#print axioms PlaqAny.qd_sh
#print axioms PlaqAny.ok_rep
#print axioms PlaqAny.tl_rep
#print axioms PlaqAny.v_sh
#print axioms PlaqAny.v0
#print axioms PlaqAny.v1
#print axioms PlaqAny.v2
#print axioms PlaqAny.v3
#print axioms PlaqAny.v_org
#print axioms PlaqAny.v_gr
#print axioms PlaqAny.site
#print axioms PlaqAny.mx
#print axioms PlaqAny.dd_nn
#print axioms PlaqAny.vd_pw
#print axioms PlaqAny.dom
#print axioms PlaqAny.ps_ev
#print axioms PlaqAny.ps_int
#print axioms PlaqAny.ss_mu
#print axioms PlaqAny.qe_dom
#print axioms PlaqAny.le_ss
#print axioms PlaqAny.prod
