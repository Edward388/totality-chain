/-
  ym/MixGrid — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route c2, part 3): the comparison of the Haar sum with
  a grid, with a factor on which nothing is replaced.
  X carries a probability sum u and stays as it is; only the n links y of (x, y) are replaced by the grid in the coordinates of Cayley.
    mix      Na for the second factor, for every x, gives Na for the pair with the same factor σ and the same error
    Dx       two pairs with the same x which differ in one link, as GridUn.Dn
    ns_mx    ym/UnNa.Ns for a kernel and a cut-off on the pairs, the conditions of GridUn.ns_mo for y only
    mx_gr    **ym/UnGrid.un_gr for the pairs: the small set and the continuity are asked for the second part only, and e₁ and the factor
             κ^n do not depend on X**
  For a slice x will be the three holonomies and y the coordinates of ym/FlatChart, in which the cut-off of the plaquettes is small outside
  the small set for every x.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.UnGrid

namespace MixGrid

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open SU2Char (cN)
open GridCmp GridBump BumpIn GridCount BumpPick GridBe GridCnt GridPt GridCon GridIv LinkNr
open YMChain (Pos)
open CubeMono (I I_mo I_ad)
open LargeCut (ws)
open SliceGp (Un unG Cf)
open PolyInv (Ri Li)
open LinkInv (Pd wn ln)
open NaProd (Na wB lB fB Bn En I_k)
open PushProd (ww px I_pr)
open PowMod GridUn
open UnGrid (wB_nn pwp)
open GridAll (Cd)

section
variable {X A B : Type} (u : X → Q) (lx : List X) (u0 : ∀ x, ratO.le ratR.zero (u x)) (u1 : I ratR u lx (fun _ => ratR.one) = ratR.one)
  (w : A → Q) (l : List A) (w' : B → Q) (l' : List B) (φ : B → A)

include u0 u1 in
/-- **a factor on which nothing is replaced** -/
theorem mix (σ e : Q) (F : X × A → Q) (h : ∀ x, Na w l w' l' φ σ e (fun y => F (x, y))) :
    Na (ww ratR u w) (px l lx) (ww ratR u w') (px l' lx) (fun z => (z.1, φ z.2)) σ e F := by
  unfold Na
  rw [I_pr, I_pr]
  show ratO.le (I ratR u lx (fun x => I ratR w' l' (fun y => F (x, φ y)))) _ ∧ ratO.le _ (ratR.add (ratR.mul _ (I ratR u lx (fun x => I ratR w' l' (fun y => F (x, φ y))))) _)
  have a1 := I_mo ratR ratO u lx u0 _ _ (fun x => (h x).1)
  have a2 := I_mo ratR ratO u lx u0 _ _ (fun x => (h x).2)
  rw [I_ad, I_k u lx e, u1] at a1
  rw [I_ad, I_k u lx e, u1, CubeMono.I_c] at a2
  have e1 : ratR.mul e ratR.one = e := by lib_ring
  rw [e1] at a1 a2
  exact ⟨a1, a2⟩

include u0 in
theorem ww_nn (w0 : ∀ z, ratO.le ratR.zero (w z)) (z : X × A) : ratO.le ratR.zero (ww ratR u w z) := ratO.mul_nonneg _ _ (u0 z.1) (w0 z.2)
include u1 in
theorem ww_1 (w1 : I ratR w l (fun _ => ratR.one) = ratR.one) : I ratR (ww ratR u w) (px l lx) (fun _ => ratR.one) = ratR.one := by
  rw [I_pr, w1]
  exact u1
end

/-- two pairs which differ in one link of the second part -/
def Dx (X : Type) (t : Q) (n : Nat) (p q : X × Cf ratR n) : Prop := p.1 = q.1 ∧ Dn t n p.2 q.2

theorem mo_x {X : Type} (t ε : Q) (n : Nat) (f : X × Cf ratR n → Q) (h : Mo (Dx X t n) ε f) (x : X) : Mo (Dn t n) ε (fun y => f (x, y)) :=
  fun y y' d => h (x, y) (x, y') ⟨rfl, d⟩

section
variable {X B : Type} (n : Nat) (u : X → Q) (lx : List X) (u0 : ∀ x, ratO.le ratR.zero (u x)) (u1 : I ratR u lx (fun _ => ratR.one) = ratR.one)
  (w : Cf ratR n → Q) (l : List (Cf ratR n)) (w' : B → Q) (l' : List B) (φ : B → Cf ratR n) (w0 : ∀ z, ratO.le ratR.zero (w z))
  (w1 : I ratR w l (fun _ => ratR.one) = ratR.one) (V : X × Cf ratR n → X × Cf ratR n → Q) (V1 : ∀ x y, ratO.le ratR.zero (V x y) ∧ ratO.le (V x y) ratR.one)
  (g : X × Cf ratR n → Q) (g1 : U1 g) (η t ε ε2 σ e : Q) (e0 : ratO.le ratR.zero ε2) (gs : ∀ x, Al η n x.2 ∨ ratO.le (g x) ε)
  (gm : Mo (Dx X t n) ε2 g) (Va : ∀ y, Mo (Dx X t n) ε2 (fun x => V x y)) (Vb : ∀ x, Mo (Dx X t n) ε2 (V x))
  (H : ∀ G : Cf ratR n → Q, (∀ x, ratO.le ratR.zero (G x)) → (∀ x, ratO.le (G x) ratR.one) → Cd η t ratR.one ε (ratR.add ε2 (ratR.add ε2 ε2)) n G → Na w l w' l' φ σ e G)

include u0 u1 g1 gs H in
theorem one_x (f : X × Cf ratR n → Q) (f1 : U1 f) (m : Mo (Dx X t n) (ratR.add ε2 (ratR.add ε2 ε2)) (fun x => ratR.mul (g x) (f x))) :
    Na (ww ratR u w) (px l lx) (ww ratR u w') (px l' lx) (fun z => (z.1, φ z.2)) σ e (fun x => ratR.mul (g x) (f x)) :=
  mix u lx u0 u1 w l w' l' φ σ e _ (fun x => one_f n w l w' l' φ (fun y => g (x, y)) (fun y => g1 (x, y)) η t ε ε2 σ e (fun y => gs (x, y)) H (fun y => f (x, y)) (fun y => f1 (x, y))
    (mo_x t _ n (fun x => ratR.mul (g x) (f x)) m x))

include u0 u1 w0 w1 V1 g1 e0 gs gm Va Vb H in
/-- **the four families** -/
theorem ns_mx (m : Nat) : UnNa.Ns (ww ratR u w) (px l lx) V g (ww ratR u w') (px l' lx) (fun z => (z.1, φ z.2)) σ e m := by
  have q0 := ww_nn u u0 w w0
  have q1 := ww_1 u lx u1 w l w1
  have W0 : ∀ z, ratO.le ratR.zero (ws ratR (ww ratR u w) g z) := fun z => ratO.mul_nonneg _ _ (g1 z).1 (q0 z)
  have W1 : ratO.le (I ratR (ws ratR (ww ratR u w) g) (px l lx) (fun _ => ratR.one)) ratR.one := by
    rw [UnNa.I_ws]
    exact ratO.le_trans _ _ _ (I_mo ratR ratO _ _ q0 _ (fun _ => ratR.one) (fun x => ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (by lib_ring : ratR.mul (g x) ratR.one = g x)) (g1 x).2))
      (R2aAbs.leq ratR ratO _ _ q1)
  have o := one_x n u lx u0 u1 w l w' l' φ g g1 η t ε ε2 σ e gs H
  have p1 := pow_1 (ws ratR (ww ratR u w) g) (px l lx) W0 W1 V V1
  exact ⟨fun k p q _ => o _ (u1_mu _ _ (V1 p) (fun z => p1 k z q)) (f_st (Dx X t n) _ _ W0 W1 V V1 ε2 e0 Va Vb g g1 gm k p q),
    o _ (fun p => p1 m p p) (f_di (Dx X t n) _ _ W0 W1 V V1 ε2 e0 Va Vb g g1 gm m),
    fun p => o _ (u1_mu _ _ (p1 m p) (p1 m p)) (f_sq (Dx X t n) _ _ W0 W1 V V1 ε2 e0 Vb g g1 gm m p),
    o _ (so_1 _ _ W0 W1 V V1 m) (f_so (Dx X t n) _ _ W0 W1 V V1 ε2 e0 Va g g1 gm m)⟩
end

section
variable (η δ μ l C1 κ : Q) (p q : Nat) (e0 : Pos ratR ratO η) (d0 : Pos ratR ratO δ) (d1 : Pos ratR ratO (ratR.add ratR.one (ratR.neg δ))) (m0 : ratO.le ratR.zero μ)
    (m1 : ratO.le (ratR.mul μ (ratR.add ratR.one (rr η))) ratR.one) (em : ratR.mul μ (cN ratR q) = cN ratR p) (hp : 1 ≤ p) (hpq : p ≤ q)
    (hl : ratR.add l l = ratR.one) (l0 : ratO.le ratR.zero l)
    (h3 : ratO.le (ratR.add (ratR.add (ratR.mul (D8 η) (D8 η)) (ratR.mul (D8 η) (D8 η))) (ratR.mul (D8 η) (D8 η))) ratR.one)
    (hC : cu p C1 = cu q (ratR.add ratR.one (ratR.add δ (ratR.add δ δ)))) (hκ : ratO.le C1 (ratR.mul κ (ratR.add ratR.one (ratR.neg δ)))) (κ1 : ratO.le ratR.one κ)
    (n m : Nat) (v W0 δ1 σ' : Q) (v0 : Pos ratR ratO v) (nW : Pos ratR ratO W0) (W1 : ratO.le W0 ratR.one) (v1 : ratO.le v ratR.one) (δ0 : Pos ratR ratO δ1)
    (δ1p : Pos ratR ratO (ratR.add ratR.one (ratR.neg δ1))) (hσ : ratO.le (ratR.mul (MeasLoss.sp κ n) (ratR.add ratR.one δ1)) (ratR.mul σ' (ratR.add ratR.one (ratR.neg δ1))))

include e0 d0 d1 m0 m1 em hp hpq hl l0 h3 hC hκ κ1 v0 nW W1 v1 δ0 δ1p hσ in
/-- **n links are replaced, X is kept** -/
theorem mx_gr : ∃ e1, Pos ratR ratO e1 ∧ ∀ t, ratO.le ratR.zero t → Pos ratR ratO (ratR.add ratR.one (ratR.neg (ratR.mul l (ratR.add ratR.one t)))) →
    ∃ (E0 a : Nat) (h : Q), ∀ (E : Nat) (w1 : Un ratR → Q) (l1 : List (Un ratR)), E0 ≤ E → (∀ u, ratO.le ratR.zero (w1 u)) → I ratR w1 l1 (fun _ => ratR.one) = ratR.one →
      (∀ f, Pd E f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f) →
      ∃ b c, ratO.le ratR.zero b ∧ ratO.le ratR.zero c ∧ ∀ (X : Type) (u : X → Q) (lx : List X), (∀ x, ratO.le ratR.zero (u x)) → I ratR u lx (fun _ => ratR.one) = ratR.one →
        ∀ (V : X × Cf ratR n → X × Cf ratR n → Q) (g : X × Cf ratR n → Q) (ε ε2 : Q), (∀ x y, ratO.le v (V x y) ∧ ratO.le (V x y) ratR.one) → U1 g →
        ratO.le W0 (I ratR (ww ratR u (wn w1 n)) (px (ln l1 n) lx) g) → ratO.le ratR.zero ε → ratO.le ratR.zero ε2 → (∀ x, Al η n x.2 ∨ ratO.le (g x) ε) → Mo (Dx X t n) ε2 g →
        (∀ y, Mo (Dx X t n) ε2 (fun x => V x y)) → (∀ x, Mo (Dx X t n) ε2 (V x)) → ratO.le (ratR.mul (ratR.mul e8 κ) (ratR.add ε (ratR.add ε2 (ratR.add ε2 ε2)))) e1 →
        MeasLoss.Un (ws ratR (ww ratR u (wn w1 n)) g) (px (ln l1 n) lx) V
          (UnNa.wc g (ww ratR u (wB (fun _ => b) n)) (fun z => (z.1, fB (gu η h) n z.2)) c) (px (lB (t3 (a * 8)) n) lx) (fun z => (z.1, fB (gu η h) n z.2)) σ' m := by
  have up := B2Box.pos_mul ratR ratO _ _ v0 nW
  have r0 := B2Box.pos_mul ratR ratO _ _ δ0 (pwp _ up ((m + 1) + (m + 1)))
  have k0 := ratO.le_trans _ _ _ LimLe.one_pos.1 κ1
  obtain ⟨e1, e10, he⟩ := GridAll.en_sm κ e8 _ k0 GridAll.e80 r0 n
  refine ⟨e1, e10, fun t t0 ht => ?_⟩
  obtain ⟨E0, a, h, H⟩ := GridAll.n_ex η δ μ l C1 κ p q e0 d0 d1 m0 m1 em hp hpq hl l0 h3 hC hκ κ1 t ratR.one e1 t0 ht LimLe.one_pos.1 e10
  refine ⟨E0, a, h, fun E w1 l1 hE w0 I1 hq => ?_⟩
  obtain ⟨b, b0, hb⟩ := H E w1 l1 hE w0 I1 hq ratR.one (ratO.le_refl _)
  obtain ⟨wn0, wn1⟩ := NaProd.un_n w1 l1 n w0 I1
  have dp : Pos ratR ratO (ratR.add ratR.one δ1) := BallMass.pos_up _ _ LimLe.one_pos (of_cert ratR ratO _ _ _ δ0.1 (by lib_ring))
  have hc : ratR.mul (invQ (ratR.add ratR.one δ1)) (ratR.add ratR.one δ1) = ratR.one := (ratR.mul_comm _ _).trans (LibRat.mul_invQ _ dp.2)
  have e11 : ratR.mul (ratR.mul ratR.one ratR.one) κ = κ := by lib_ring
  rw [e11] at hb
  refine ⟨b, invQ (ratR.add ratR.one δ1), b0, (SphPos.inv_pos _ dp).1, fun X u lx u0 u1 V g ε ε2 hV g1 hW ε0 ε20 gs gm Va Vb hs => ?_⟩
  have V1 : ∀ x y, ratO.le ratR.zero (V x y) ∧ ratO.le (V x y) ratR.one := fun x y => ⟨ratO.le_trans _ _ _ v0.1 (hV x y).1, (hV x y).2⟩
  have e3 := nn_add ratR ratO _ _ ε20 (nn_add ratR ratO _ _ ε20 ε20)
  have N := ns_mx n u lx u0 u1 (wn w1 n) (ln l1 n) (wB (fun _ => b) n) (lB (t3 (a * 8)) n) (fB (gu η h) n) wn0 wn1 V V1 g g1 η t ε ε2 _ _ ε20 gs gm Va Vb
    (fun G G0 GF hG => hb n G ε _ G0 GF ε0 e3 hG) m
  refine UnNa.un_na (ww ratR u (wn w1 n)) (px (ln l1 n) lx) V g (ww ratR u (wB (fun _ => b) n)) (px (lB (t3 (a * 8)) n) lx) (fun z => (z.1, fB (gu η h) n z.2))
    (ww_nn u u0 _ wn0) (fun x => (g1 x).1) v W0 v0.1 (fun x y => (hV x y).1) nW.1 hW
    _ _ δ1 _ σ' m N ?_ ?_ δ0.1 (he _ ?_) hc (SphPos.inv_pos _ dp).1 δ1p hσ (ww_nn u u0 _ (wB_nn _ (fun _ => b0) n))
  · exact of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ v0.1 (to_sub ratR ratO _ _ W1)) (by lib_ring)
  · exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ v0.1 (to_sub ratR ratO _ _ W1)) (to_sub ratR ratO _ _ v1)) (by lib_ring)
  · exact of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ hs) (by
      generalize e8 = u
      lib_ring)
end

end MixGrid
#print axioms MixGrid.mix
#print axioms MixGrid.ww_nn
#print axioms MixGrid.ww_1
#print axioms MixGrid.mo_x
#print axioms MixGrid.one_x
#print axioms MixGrid.ns_mx
#print axioms MixGrid.mx_gr
