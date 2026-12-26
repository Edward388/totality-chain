/-
  ym/TimeGap — T45, CL1-b3 (Band0, route 3, step 1): a gap of every kernel with two positive pointwise bounds, without eigenvalues.
  For a kernel A on a slice let wd A be the antisymmetric kernel on pairs of slices of ym/WedgeLoss and
    sm A   the symmetric one,  h (A(x, y) A(x', y') + A(x, y') A(x', y)),  h = 1/2.
    sm_cmp   sm A ∘ sm B = sm (A ∘ B);  sm_kp the powers;  sm_tr  tr (sm A) = h (z² + Z2)
    wd_dom   if c ≤ A ≤ C, c ≥ 0 and (1 − θ) C² ≤ c² then |wd A| ≤ θ sm A at every point
    kp_dom   hence |(wd A)^(n+1)| ≤ θ^(n+1) (sm A)^(n+1)
    gap_pt   **z² − Z2 ≤ θ^(n+1) (z² + Z2)**, z = tr V^(n+1), Z2 = ∬ (V^(n+1))²
  So the loss of the time doubling tends to 1 exponentially in the number n of steps.  The rate 1 − θ = c²/C² is exponentially small in
  the volume of the slice when V is the step kernel of the lattice.  Lean 4 core only, no axioms.
-/
import ym.OpPow
import ym.WedgeLoss
import ym.ObsRefl

namespace TimeGap

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing HaarGenP HaarGenI SphPos IntPos LinkOut SlabInt SliceKer SliceFlux
open IntCS (lin ev_lin)
open RadMom (ab)
open LinkIntegral (pwR)
open GramCorr (int_l int_two2 pv Pd Zz Gp)
open WedgeLoss (hf hf2 hf_id wd wd_val ev spl ip4 Fi fi_val fi_int cat4 lnap wd_kp wd_tr)
open OpPow (Dom dom_cmp dom_tr)

section
variable (S : Nat)

/-! ## the symmetric kernel on pairs -/

def sm (A : MP) : MP := lin hf hf (mpMul (pk S 4 0 2 A) (pk S 4 1 3 A)) (mpMul (pk S 4 0 3 A) (pk S 4 1 2 A))

theorem sm_val (A : MP) (x x' y y' : Cf) (hx : x.length = S) (hx' : x'.length = S) (hy : y.length = S) (hy' : y'.length = S) :
    evC SU2.N (sm S A) (cat [x ++ x', y ++ y']) =
      ratR.add (ratR.mul hf (ratR.mul (ev A x y) (ev A x' y'))) (ratR.mul hf (ratR.mul (ev A x y') (ev A x' y))) := by
  have b : Bk S [x, x', y, y'] := b4 hx hx' hy hy'
  have p02 := pk_val S [x, x', y, y'] 0 2 A b (show 0 < 4 by decide) (show 2 < 4 by decide) hx hy
  have p13 := pk_val S [x, x', y, y'] 1 3 A b (show 1 < 4 by decide) (show 3 < 4 by decide) hx' hy'
  have p03 := pk_val S [x, x', y, y'] 0 3 A b (show 0 < 4 by decide) (show 3 < 4 by decide) hx hy'
  have p12 := pk_val S [x, x', y, y'] 1 2 A b (show 1 < 4 by decide) (show 2 < 4 by decide) hx' hy
  rw [cat4]
  unfold sm
  rw [ev_lin, evC_mul SU2, evC_mul SU2]
  exact congr (congrArg _ (congrArg _ (congr (congrArg _ p02) p13))) (congrArg _ (congr (congrArg _ p03) p12))

/-- **the composition on pairs** -/
theorem sm_cmp (A B : MP) : VE (S + S) (cmp (S + S) (sm S A) (sm S B)) (sm S (cmp S A B)) := fun p q hp hq up uq => by
  obtain ⟨x, x', e, hx, hx', ux, ux'⟩ := spl S p hp up
  obtain ⟨y, y', e', hy, hy', uy, uy'⟩ := spl S q hq uq
  have k := ip4 S (Fi (S + S) (sm S A) (sm S B) p q) (Fi S A B x y) (Fi S A B x y') (Fi S A B x' y) (Fi S A B x' y')
    (Fi S A B x' y') (Fi S A B x' y) (Fi S A B x y') (Fi S A B x y)
    (ratR.mul hf hf) (ratR.mul hf hf) (ratR.mul hf hf) (ratR.mul hf hf) (fun z z' hz hz' uz uz' => by
      have lz : (z ++ z').length = S + S := by
        rw [lnap, hz, hz']
      rw [fi_val (S + S) _ _ p q (z ++ z') hp hq lz, fi_val S A B x y z hx hy hz, fi_val S A B x y' z hx hy' hz, fi_val S A B x' y z hx' hy hz, fi_val S A B x' y' z hx' hy' hz,
        fi_val S A B x' y' z' hx' hy' hz', fi_val S A B x' y z' hx' hy hz', fi_val S A B x y' z' hx hy' hz', fi_val S A B x y z' hx hy hz', e, e']
      have v1 := sm_val S A x x' z z' hx hx' hz hz'
      have v2 := sm_val S B z z' y y' hz hz' hy hy'
      refine (congr (congrArg _ v1) v2).trans ?_
      generalize ev A x z = a1
      generalize ev A x' z' = a2
      generalize ev A x z' = a3
      generalize ev A x' z = a4
      generalize ev B z y = b1
      generalize ev B z' y' = b2
      generalize ev B z y' = b3
      generalize ev B z' y = b4
      generalize hf = h
      lib_ring)
  rw [fi_int, fi_int, fi_int, fi_int, fi_int] at k
  refine k.trans ?_
  rw [e, e', sm_val S (cmp S A B) x x' y y' hx hx' hy hy']
  generalize ev (cmp S A B) x y = c1
  generalize ev (cmp S A B) x' y' = c2
  generalize ev (cmp S A B) x y' = c3
  generalize ev (cmp S A B) x' y = c4
  have r : ratR.mul hf (ratR.add (ratR.mul c1 c2) (ratR.mul c3 c4)) =
      ratR.mul (ratR.add hf hf) (ratR.mul hf (ratR.add (ratR.mul c1 c2) (ratR.mul c3 c4))) := (hf_id _).symm
  refine Eq.trans ?_ (r.symm.trans ?_)
  · generalize hf = h
    lib_ring
  · generalize hf = h
    lib_ring

theorem sm_ext (A B : MP) (h : VE S A B) : VE (S + S) (sm S A) (sm S B) := fun p q hp hq up uq => by
  obtain ⟨x, x', e, hx, hx', ux, ux'⟩ := spl S p hp up
  obtain ⟨y, y', e', hy, hy', uy, uy'⟩ := spl S q hq uq
  rw [e, e', sm_val S A x x' y y' hx hx' hy hy', sm_val S B x x' y y' hx hx' hy hy']
  unfold ev
  rw [h x y hx hy ux uy, h x' y' hx' hy' ux' uy', h x y' hx hy' ux uy', h x' y hx' hy ux' uy]

/-- the powers -/
theorem sm_kp (V : MP) : ∀ n, VE (S + S) (kp (S + S) (sm S V) n) (sm S (kp S V n))
  | 0 => ve_refl _ _
  | n + 1 => fun p q hp hq up uq =>
    (cmp_ext (S + S) _ _ _ _ (ve_refl _ (sm S V)) (sm_kp V n) p q hp hq up uq).trans (sm_cmp S V (kp S V n) p q hp hq up uq)

/-- z² + Z2 -/
def Gs (A : MP) : Q := ratR.add (ratR.mul (tr S A) (tr S A)) (Zz S A)

/-- **the trace** -/
theorem sm_tr (A : MP) (hA : Sy S A) : tr (S + S) (sm S A) = ratR.mul hf (Gs S A) := by
  unfold tr
  rw [int_eq (S + S) _ (lin hf hf (Pd S A) (mpMul A A)) (fun c hc uc => ?_), int_l]
  · unfold Pd
    rw [int_two2]
    unfold Gs Zz
    generalize ratR.mul (tr S A) (tr S A) = x
    generalize integN SU2 haarSU2 (S + S) (mpMul A A) = y
    generalize hf = h
    lib_ring
  · obtain ⟨x, x', e, hx, hx', ux, ux'⟩ := spl S c hc uc
    have ec : x ++ x' = cat [x, x'] := by
      show x ++ x' = x ++ (x' ++ [])
      rw [apnil]
    rw [pk1 (S + S) (sm S A) c hc, e, sm_val S A x x' x x' hx hx' hx hx', ev_lin, ec]
    unfold Pd
    rw [evC_mul SU2, evC_mul SU2, (pv S A x x' hx hx').1, (pv S A x x' hx hx').2]
    unfold ev
    rw [hA x' x hx' hx ux' ux]
    generalize evC SU2.N A (cat [x, x]) = a1
    generalize evC SU2.N A (cat [x', x']) = a2
    generalize evC SU2.N A (cat [x, x']) = a3
    generalize hf = h
    show _ = ratR.add (ratR.mul h (ratR.mul a2 a1)) (ratR.mul h (ratR.mul a3 a3))
    lib_ring

/-! ## multiples of a kernel -/

def sc (c : Q) (A : MP) : MP := mpScale c [] A

theorem sc_ev (c : Q) (A : MP) (z : Cf) : evC SU2.N (sc c A) z = ratR.mul c (evC SU2.N A z) := HaarGenE.evC_scale0 SU2 c A z

theorem sc_cmp (a b : Q) (A B : MP) : VE S (cmp S (sc a A) (sc b B)) (sc (ratR.mul a b) (cmp S A B)) := fun x y hx hy _ _ => by
  rw [sc_ev]
  show evC SU2.N (iL S _) _ = ratR.mul _ (evC SU2.N (iL S _) _)
  rw [iL_fz, iL_fz]
  refine Eq.trans ?_ (HaarGenS.integN_scale SU2 haarSU2 S (ratR.mul a b) _)
  refine int_eq S _ _ (fun z hz _ => ?_)
  rw [HaarGenE.evC_scale0 SU2, fz_val S _ z _ hz, fz_val S _ z _ hz, cmp_in S (sc a A) (sc b B) z x y hz hx hy, cmp_in S A B z x y hz hx hy, sc_ev, sc_ev]
  generalize evC SU2.N A (cat [x, z]) = p
  generalize evC SU2.N B (cat [z, y]) = q
  lib_ring

theorem sc_tr (c : Q) (A : MP) : tr S (sc c A) = ratR.mul c (tr S A) := by
  unfold tr
  refine Eq.trans ?_ (HaarGenS.integN_scale SU2 haarSU2 S c _)
  refine int_eq S _ _ (fun x hx _ => ?_)
  rw [HaarGenE.evC_scale0 SU2, pk1 S _ x hx, pk1 S _ x hx, sc_ev]

/-! ## the pointwise bound -/

theorem hf_nn : ratO.le ratR.zero hf := ClosedCyc.le_dec .z (.l 5000) (by decide +kernel)

theorem mul4 (c C a b : Q) (hc : ratO.le ratR.zero c) (a1 : ratO.le c a) (a2 : ratO.le a C) (b1 : ratO.le c b) (b2 : ratO.le b C) :
    ratO.le (ratR.mul c c) (ratR.mul a b) ∧ ratO.le (ratR.mul a b) (ratR.mul C C) := by
  have a0 := ratO.le_trans _ _ _ hc a1
  have b0 := ratO.le_trans _ _ _ hc b1
  have C0 := ratO.le_trans _ _ _ a0 a2
  constructor
  · exact UVRec.of_cert ratR ratO _ _ _ (LimLe.add_nn _ _ (ratO.mul_nonneg _ _ (UVRec.to_sub ratR ratO _ _ a1) b0) (ratO.mul_nonneg _ _ hc (UVRec.to_sub ratR ratO _ _ b1))) (by lib_ring)
  · exact UVRec.of_cert ratR ratO _ _ _ (LimLe.add_nn _ _ (ratO.mul_nonneg _ _ (UVRec.to_sub ratR ratO _ _ a2) b0) (ratO.mul_nonneg _ _ C0 (UVRec.to_sub ratR ratO _ _ b2))) (by lib_ring)

/-- the arithmetic -/
theorem half_d (c2 C2 θ P R h : Q) (h0 : ratO.le ratR.zero h) (t0 : ratO.le ratR.zero θ) (t1 : ratO.le θ ratR.one) (hθ : ratO.le (ratR.mul (ratR.add ratR.one (ratR.neg θ)) C2) c2)
    (R0 : ratO.le ratR.zero R) (P1 : ratO.le P C2) (R1 : ratO.le c2 R) : ratO.le (ratR.add (ratR.mul h P) (ratR.mul (ratR.neg h) R)) (ratR.mul θ (ratR.add (ratR.mul h P) (ratR.mul h R))) := by
  have a := ratO.mul_nonneg _ _ (UVRec.to_sub ratR ratO _ _ t1) (UVRec.to_sub ratR ratO _ _ P1)
  have b := LimLe.add_nn _ _ (LimLe.add_nn _ _ a (UVRec.to_sub ratR ratO _ _ hθ)) (LimLe.add_nn _ _ (UVRec.to_sub ratR ratO _ _ R1) (ratO.mul_nonneg _ _ t0 R0))
  exact UVRec.of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ h0 b) (by lib_ring)

/-- **the antisymmetric kernel against the symmetric one** -/
theorem wd_dom (A : MP) (c C θ : Q) (hc : ratO.le ratR.zero c) (t0 : ratO.le ratR.zero θ) (t1 : ratO.le θ ratR.one)
    (hθ : ratO.le (ratR.mul (ratR.add ratR.one (ratR.neg θ)) (ratR.mul C C)) (ratR.mul c c))
    (h : ∀ x y : Cf, x.length = S → y.length = S → UC x → UC y → ratO.le c (evC SU2.N A (cat [x, y])) ∧ ratO.le (evC SU2.N A (cat [x, y])) C) :
    Dom (S + S) (wd S A) (sc θ (sm S A)) := fun p q hp hq up uq => by
  obtain ⟨x, x', e, hx, hx', ux, ux'⟩ := spl S p hp up
  obtain ⟨y, y', e', hy, hy', uy, uy'⟩ := spl S q hq uq
  rw [sc_ev, e, e', wd_val S A x x' y y' hx hx' hy hy', sm_val S A x x' y y' hx hx' hy hy']
  have h1 := h x y hx hy ux uy
  have h2 := h x' y' hx' hy' ux' uy'
  have h3 := h x y' hx hy' ux uy'
  have h4 := h x' y hx' hy ux' uy
  have p1 := mul4 c C _ _ hc h1.1 h1.2 h2.1 h2.2
  have p2 := mul4 c C _ _ hc h3.1 h3.2 h4.1 h4.2
  have c0 := SphPos.sq0 c
  constructor
  · exact half_d _ _ θ _ _ hf hf_nn t0 t1 hθ (ratO.le_trans _ _ _ c0 p2.1) p1.2 p2.1
  · have r := half_d _ _ θ _ _ hf hf_nn t0 t1 hθ (ratO.le_trans _ _ _ c0 p1.1) p2.2 p1.1
    refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) (ratO.le_trans _ _ _ r (R2aAbs.leq ratR ratO _ _ ?_))
    · unfold ev
      generalize evC SU2.N A (cat [x, y]) = a1
      generalize evC SU2.N A (cat [x', y']) = a2
      generalize evC SU2.N A (cat [x, y']) = a3
      generalize evC SU2.N A (cat [x', y]) = a4
      generalize hf = h
      lib_ring
    · unfold ev
      generalize evC SU2.N A (cat [x, y]) = a1
      generalize evC SU2.N A (cat [x', y']) = a2
      generalize evC SU2.N A (cat [x, y']) = a3
      generalize evC SU2.N A (cat [x', y]) = a4
      generalize hf = h
      lib_ring

/-- **the powers** -/
theorem kp_dom (A B : MP) (θ : Q) (h : Dom S A (sc θ B)) : ∀ n, Dom S (kp S A n) (sc (pwR ratR θ (n + 1)) (kp S B n))
  | 0 => fun x y hx hy ux uy => by
    have a := h x y hx hy ux uy
    rw [sc_ev] at a ⊢
    rw [show pwR ratR θ (0 + 1) = θ from ratR.one_mul θ]
    exact a
  | n + 1 => fun x y hx hy ux uy => by
    have a := dom_cmp S _ _ _ _ h (kp_dom A B θ h n) x y hx hy ux uy
    rw [sc_cmp S θ (pwR ratR θ (n + 1)) B (kp S B n) x y hx hy ux uy, sc_ev, ratR.mul_comm θ] at a
    rw [sc_ev]
    exact a

/-- **the gap** -/
theorem gap_pt (V : MP) (hV : Sy S V) (c C θ : Q) (hc : ratO.le ratR.zero c) (t0 : ratO.le ratR.zero θ) (t1 : ratO.le θ ratR.one)
    (hθ : ratO.le (ratR.mul (ratR.add ratR.one (ratR.neg θ)) (ratR.mul C C)) (ratR.mul c c))
    (h : ∀ x y : Cf, x.length = S → y.length = S → UC x → UC y → ratO.le c (evC SU2.N V (cat [x, y])) ∧ ratO.le (evC SU2.N V (cat [x, y])) C) (n : Nat) :
    ratO.le (Gp S (kp S V n)) (ratR.mul (pwR ratR θ (n + 1)) (Gs S (kp S V n))) := by
  have a := (dom_tr (S + S) _ _ (kp_dom (S + S) _ _ θ (wd_dom S V c C θ hc t0 t1 hθ h) n)).1
  rw [sc_tr, tr_ext (S + S) _ _ (wd_kp S V n), tr_ext (S + S) _ _ (sm_kp S V n), wd_tr S _ (kp_sym S V hV n), sm_tr S _ (kp_sym S V hV n)] at a
  have b := ratO.add_le_add _ _ _ _ a a
  generalize Gp S (kp S V n) = x at b ⊢
  generalize Gs S (kp S V n) = y at b ⊢
  generalize pwR ratR θ (n + 1) = k at b ⊢
  refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) (ratO.le_trans _ _ _ b (R2aAbs.leq ratR ratO _ _ ?_))
  · refine (hf_id x).symm.trans ?_
    generalize hf = h
    lib_ring
  · refine Eq.trans ?_ (hf_id (ratR.mul k y))
    generalize hf = h
    lib_ring

end

end TimeGap

#print axioms TimeGap.sm_cmp
#print axioms TimeGap.sm_tr
#print axioms TimeGap.wd_dom
#print axioms TimeGap.kp_dom
#print axioms TimeGap.gap_pt
