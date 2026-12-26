/-
  ym/RepBd — T45, CL3, connected correlations, step 12b: the two traces of ym/RepKer against the losses.
    form, wd_form   the quadratic form of ym/OpPow at a symmetric kernel k is tr (A ∘ k ∘ k)
    wd_bd      for a kernel M on pairs with |M| ≤ G ⊗ G, G symmetric:
               **tr (M ∘ wd (k ∘ k))^(2^j) ≤ (Gp (k ∘ k) / 2)^(2^j) (tr G^(2^j))², j ≥ 1**, Gp (K) = (tr K)² − tr (K ∘ K)
    a1_dom     the odd part of W ⊗ U is bounded by U ⊗ U when |W| ≤ U
    corr_bd    **with P and R the kernels of 2 p + 2 and 2 r + 2 steps and W, X insertions on m + 1 and m' + 1 steps, the traces E1 and E2 of
               ym/RepKer, whose sum is half the connected correlation, are bounded in this way by Gp (P) and Gp (R)**
  Gp (P) is small when the loss of the box with 2 p + 2 time steps is small (ym/TimeDecay), so the correlation decays in the distance.
  No constant depends on the slice.  Kernel level, at a fixed truncation.  Lean 4 core only, no axioms.
-/
import ym.RepKer

namespace RepBd

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing HaarGenP HaarGenI SphPos IntPos LinkOut SlabInt SliceKer SliceFlux
open IntCS (lin ev_lin)
open RadMom (ab)
open GramCorr (Gp)
open OpPow (evm ecat Dom dom_cmp m2 ip Ap m2_ap vA vZ sqk cmp_sy pow_dom)
open StepPair (tr_two tr_cyc hf_nn)
open TimeDecay (pw)
open WedgeLoss (hf hf_id wd wd_cmp wd_tr wd_sym spl)
open LocIns (Sw sw_sy sw_tr sw_dom half_le)
open ObsRefl (ve_tr ve_sm)
open RepKer

section
variable (S : Nat)

/-! ## the quadratic form at a kernel -/

theorem ip_k (k : MP) (hk : Sy S k) : ip S S k k = tr S (cmp S k k) := (tr_cmp S k k hk).symm

theorem form (k A : MP) (hk : Sy S k) (hA : Sy S A) : m2 S S k k A = tr S (cmp S A (cmp S k k)) := by
  have e : ip S S k (Ap S S A k) = integN SU2 haarSU2 (S + S) (mpMul k (cmp S A k)) := int_eq _ _ _ (fun c hc uc => by
    obtain ⟨x, w, e, hx, hw, ux, uw⟩ := spl S c hc uc
    have v : evC SU2.N (Ap S S A k) (x ++ w) = evC SU2.N (cmp S A k) (cat [x, w]) := iL_ext S _ _ _ _ (fun z hz uz => by
      rw [evm, vA S S z x w hz hx hw, vZ S S z x w hz hx hw, cmp_in S A k z x w hz hx hw, hA z x hz hx uz ux, ← ecat z w])
    rw [evm, evm, e, v, ← ecat x w])
  rw [m2_ap, e, ← tr_cmp S k (cmp S A k) hk, tr_cyc S k]
  exact tr_ext S _ _ (assoc S A k k)

/-! ## the powers of a product kernel -/

theorem sqk_ext : ∀ (j : Nat) (A A' : MP), VE S A A' → VE S (sqk S A j) (sqk S A' j)
  | 0, _, _, h => h
  | j + 1, A, A', h => sqk_ext j (cmp S A A) (cmp S A' A') (cmp_ext S _ _ _ _ h h)

theorem sqk_tn : ∀ (j : Nat) (G : MP), VE (S + S) (sqk (S + S) (tn S G G) j) (tn S (sqk S G j) (sqk S G j))
  | 0, _ => ve_refl _ _
  | j + 1, G => ve_tr _ _ _ _ (sqk_ext (S + S) j _ _ (tn_cmp S G G G G)) (sqk_tn j (cmp S G G))

theorem tn_sy (G : MP) (hG : Sy S G) : Sy (S + S) (tn S G G) := fun p q hp hq up uq => by
  obtain ⟨x, x', e, hx, hx', ux, ux'⟩ := spl S p hp up
  obtain ⟨y, y', e', hy, hy', uy, uy'⟩ := spl S q hq uq
  rw [e, e', tn_val S G G x x' y y' hx hx' hy hy', tn_val S G G y y' x x' hy hy' hx hx', hG x y hx hy ux uy, hG x' y' hx' hy' ux' uy']

/-- **a dominated kernel against an antisymmetric square** -/
theorem wd_bd (k M G : MP) (hk : Sy S k) (hG : Sy S G) (hd : Dom (S + S) M (tn S G G)) (j : Nat) :
    ratO.le (pw (tr (S + S) (cmp (S + S) M (wd S (cmp S k k)))) (j + 1))
      (ratR.mul (pw (ratR.mul hf (Gp S (cmp S k k))) (j + 1)) (ratR.mul (tr S (sqk S G (j + 1))) (tr S (sqk S G (j + 1))))) := by
  have hw := wd_sym S k hk
  have hT := tn_sy S G hG
  have c := wd_cmp S k k
  have q := pow_dom (S + S) (S + S) (wd S k) (Sw (S + S) M) (tn S G G) (sw_sy (S + S) M) (sw_dom (S + S) M (tn S G G) hT hd) j
  rw [form (S + S) (wd S k) (Sw (S + S) M) hw (sw_sy (S + S) M), sw_tr (S + S) M _ (cmp_sy (S + S) (wd S k) hw), ip_k (S + S) (wd S k) hw,
    tr_ext _ _ _ c, wd_tr S (cmp S k k) (cmp_sy S k hk), tr_ext _ _ _ (sqk_tn S (j + 1) G), tn_tr, tr_ext _ _ _ (cmp_ext _ _ _ _ _ (ve_refl _ M) c)] at q
  exact q

/-! ## domination -/

theorem dom_ve (A V V' : MP) (h : Dom S A V) (e : VE S V V') : Dom S A V' := fun x y hx hy ux uy => by
  rw [← e x y hx hy ux uy]
  exact h x y hx hy ux uy

theorem tn_dom (A B V V' : MP) (h : Dom S A V) (h' : Dom S B V') : Dom (S + S) (tn S A B) (tn S V V') := fun p q hp hq up uq => by
  obtain ⟨x, x', e, hx, hx', ux, ux'⟩ := spl S p hp up
  obtain ⟨y, y', e', hy, hy', uy, uy'⟩ := spl S q hq uq
  rw [e, e', tn_val S A B x x' y y' hx hx' hy hy', tn_val S V V' x x' y y' hx hx' hy hy']
  exact HomPos.ab_mul2 _ _ _ _ (h x y hx hy ux uy) (h' x' y' hx' hy' ux' uy')

/-- the half difference of two numbers -/
theorem hd_ab (a b v : Q) (ha : ab ratR ratO a v) (hb : ab ratR ratO b v) : ab ratR ratO (ratR.add (ratR.mul hf a) (ratR.mul (ratR.neg hf) b)) v := by
  have h1 := half_le a (ratR.neg b) v ha.1 hb.2
  have h2 := half_le (ratR.neg a) b v ha.2 hb.1
  refine ⟨ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) h1, ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) h2⟩
  · generalize hf = f
    lib_ring
  · generalize hf = f
    lib_ring

theorem a1_dom (W U : MP) (h : Dom S W U) (hU : Dom S U U) : Dom (S + S) (A1 S W U) (tn S U U) := fun x y hx hy ux uy => by
  unfold A1
  rw [ev_lin]
  exact hd_ab _ _ _ (tn_dom S W U U U h hU x y hx hy ux uy) (tn_dom S U W U U hU h x y hx hy ux uy)

/-! ## the two traces -/

variable (W U X Y : MP) (hW : Dom S W U) (hU : Dom S U U) (hX : Dom S X Y) (hY : Dom S Y Y)
include hW hU hX hY

theorem e1_bd (k R G : MP) (hk : Sy S k) (hR : Dom S R R) (hG : Sy S G) (e : VE S (cmp S (cmp S Y R) U) G) (j : Nat) :
    ratO.le (pw (E1 S W U (cmp S k k) X Y R) (j + 1)) (ratR.mul (pw (ratR.mul hf (Gp S (cmp S k k))) (j + 1)) (ratR.mul (tr S (sqk S G (j + 1))) (tr S (sqk S G (j + 1))))) := by
  have t : E1 S W U (cmp S k k) X Y R = tr (S + S) (cmp (S + S) (cmp (S + S) (tn S (cmp S X R) (cmp S Y R)) (A1 S W U)) (wd S (cmp S k k))) := by
    unfold E1
    rw [tr_cyc]
    exact tr_ext _ _ _ (ve_sm _ _ _ (assoc (S + S) _ _ _))
  rw [t]
  refine wd_bd S k _ G hk hG ?_ j
  refine dom_ve (S + S) _ _ _ (dom_cmp (S + S) _ _ _ _ (tn_dom S _ _ _ _ (dom_cmp S X Y R R hX hR) (dom_cmp S Y Y R R hY hR)) (a1_dom S W U hW hU)) ?_
  refine ve_tr _ _ _ _ (tn_cmp S _ _ _ _) (fun p q hp hq up uq => ?_)
  obtain ⟨x, x', e1, hx, hx', ux, ux'⟩ := spl S p hp up
  obtain ⟨y, y', e2, hy, hy', uy, uy'⟩ := spl S q hq uq
  rw [e1, e2, tn_val S _ _ x x' y y' hx hx' hy hy', tn_val S _ _ x x' y y' hx hx' hy hy', e x y hx hy ux uy, e x' y' hx' hy' ux' uy']

theorem e2_bd (k P G : MP) (hk : Sy S k) (hP : Dom S P P) (hG : Sy S G) (e : VE S (cmp S U (cmp S P Y)) G) (j : Nat) :
    ratO.le (pw (E2 S W U P X Y (cmp S k k)) (j + 1)) (ratR.mul (pw (ratR.mul hf (Gp S (cmp S k k))) (j + 1)) (ratR.mul (tr S (sqk S G (j + 1))) (tr S (sqk S G (j + 1))))) := by
  unfold E2
  refine wd_bd S k _ G hk hG ?_ j
  refine dom_ve (S + S) _ _ _ (dom_cmp (S + S) _ _ _ _ (a1_dom S W U hW hU) (tn_dom S _ _ _ _ (dom_cmp S P P X Y hP hX) (dom_cmp S P P Y Y hP hY))) ?_
  refine ve_tr _ _ _ _ (tn_cmp S _ _ _ _) (fun p q hp hq up uq => ?_)
  obtain ⟨x, x', e1, hx, hx', ux, ux'⟩ := spl S p hp up
  obtain ⟨y, y', e2, hy, hy', uy, uy'⟩ := spl S q hq uq
  rw [e1, e2, tn_val S _ _ x x' y y' hx hx' hy hy', tn_val S _ _ x x' y y' hx hx' hy hy', e x y hx hy ux uy, e x' y' hx' hy' ux' uy']

end

/-! ## powers of the step kernel -/

section
variable (S : Nat) (V : MP) (hV : Sy S V) (hD : Dom S V V)

include hD in
theorem kp_dd : ∀ n, Dom S (kp S V n) (kp S V n)
  | 0 => hD
  | n + 1 => dom_cmp S _ _ _ _ hD (kp_dd n)

include hV hD in
/-- **the connected correlation of two observables with 2 p + 2 and 2 r + 2 free steps between them** -/
theorem corr_bd (W X : MP) (m m' p r : Nat) (hW : Dom S W (kp S V m)) (hX : Dom S X (kp S V m')) (j : Nat) :
    ratO.le (pw (E1 S W (kp S V m) (cmp S (kp S V p) (kp S V p)) X (kp S V m') (cmp S (kp S V r) (kp S V r))) (j + 1))
        (ratR.mul (pw (ratR.mul hf (Gp S (cmp S (kp S V p) (kp S V p)))) (j + 1))
          (ratR.mul (tr S (sqk S (kp S V (m' + (r + r + 1) + 1 + m + 1)) (j + 1))) (tr S (sqk S (kp S V (m' + (r + r + 1) + 1 + m + 1)) (j + 1))))) ∧
      ratO.le (pw (E2 S W (kp S V m) (cmp S (kp S V p) (kp S V p)) X (kp S V m') (cmp S (kp S V r) (kp S V r))) (j + 1))
        (ratR.mul (pw (ratR.mul hf (Gp S (cmp S (kp S V r) (kp S V r)))) (j + 1))
          (ratR.mul (tr S (sqk S (kp S V (m + (p + p + 1 + m' + 1) + 1)) (j + 1))) (tr S (sqk S (kp S V (m + (p + p + 1 + m' + 1) + 1)) (j + 1))))) := by
  have K := kp_dd S V hD
  have Y := kp_sym S V hV
  have d : ∀ n, Dom S (cmp S (kp S V n) (kp S V n)) (cmp S (kp S V n) (kp S V n)) := fun n => dom_cmp S _ _ _ _ (K n) (K n)
  have a := fun n n' => ve_sm S _ _ (kp_add S V n' n)
  have r0 := ve_refl S
  refine ⟨e1_bd S W _ X _ hW (K m) hX (K m') (kp S V p) _ _ (Y p) (d r) (Y _) ?_ j, e2_bd S W _ X _ hW (K m) hX (K m') (kp S V r) _ _ (Y r) (d p) (Y _) ?_ j⟩
  · refine ve_tr S _ _ _ (cmp_ext S _ _ _ _ (ve_tr S _ _ _ (cmp_ext S _ _ _ _ (r0 _) (a r r)) (a m' (r + r + 1))) (r0 _)) ?_
    exact a (m' + (r + r + 1) + 1) m
  · refine ve_tr S _ _ _ (cmp_ext S _ _ _ _ (r0 _) (ve_tr S _ _ _ (cmp_ext S _ _ _ _ (a p p) (r0 _)) (a (p + p + 1) m'))) ?_
    exact a m (p + p + 1 + m' + 1)

end

end RepBd

#print axioms RepBd.form
#print axioms RepBd.wd_bd
#print axioms RepBd.a1_dom
#print axioms RepBd.corr_bd
