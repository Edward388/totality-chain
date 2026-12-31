/-
  ym/MixExp — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route c2, part 8): the allowed error of the comparison of
  ym/MixGrid as a power of the weight of the cut-off.
    en_ex    the error E_n of n links is at most r when its unit is at most 2 r C, C independent of r
    mx_ex    **MixGrid.mx_gr with e₁ = C W₀^(2 m + 2), C > 0 independent of the weight W₀ of the cut-off**
  In MixGrid.mx_gr e₁ is given after W₀ without its size.  With ym/CutMass (W₀ ≥ a power of 1/M) and ym/PolyGeo the degree M of the cut-off
  can then be chosen first.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.MixGrid
import ym.SmallVol

namespace MixExp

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

open MixGrid

/-- the error is linear in its unit -/
theorem en_ex (σ K : Q) (s0 : ratO.le ratR.zero σ) (K0 : ratO.le ratR.zero K) (n : Nat) :
    ∃ C, Pos ratR ratO C ∧ ∀ r, Pos ratR ratO r → ∀ e, ratO.le e (ratR.add (ratR.mul r C) (ratR.mul r C)) → ratO.le (En σ K e n) r := by
  obtain ⟨C, C0, h⟩ := GridAll.en_sm σ K ratR.one s0 K0 LimLe.one_pos n
  have g0 : ∀ n, ratO.le ratR.zero (En σ K ratR.one n) := fun n => by
    induction n with
    | zero => exact ratO.le_refl _
    | succ n ih => exact nn_add ratR ratO _ _ LimLe.one_pos.1 (ratO.mul_nonneg _ _ s0 (ratO.mul_nonneg _ _ K0 ih))
  refine ⟨C, C0, fun r r0 e he => ?_⟩
  have a := h _ (ratO.le_refl _)
  rw [GridAll.en_li] at a ⊢
  have b := ratO.mul_nonneg _ _ r0.1 (to_sub ratR ratO _ _ a)
  have c := ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ he) (g0 n)
  generalize En σ K ratR.one n = u at b c ⊢
  exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ b c) (by lib_ring)

section
variable (η δ μ l C1 κ : Q) (p q : Nat) (e0 : Pos ratR ratO η) (d0 : Pos ratR ratO δ) (d1 : Pos ratR ratO (ratR.add ratR.one (ratR.neg δ))) (m0 : ratO.le ratR.zero μ)
    (m1 : ratO.le (ratR.mul μ (ratR.add ratR.one (rr η))) ratR.one) (em : ratR.mul μ (cN ratR q) = cN ratR p) (hp : 1 ≤ p) (hpq : p ≤ q)
    (hl : ratR.add l l = ratR.one) (l0 : ratO.le ratR.zero l)
    (h3 : ratO.le (ratR.add (ratR.add (ratR.mul (D8 η) (D8 η)) (ratR.mul (D8 η) (D8 η))) (ratR.mul (D8 η) (D8 η))) ratR.one)
    (hC : cu p C1 = cu q (ratR.add ratR.one (ratR.add δ (ratR.add δ δ)))) (hκ : ratO.le C1 (ratR.mul κ (ratR.add ratR.one (ratR.neg δ)))) (κ1 : ratO.le ratR.one κ)
    (n m : Nat) (v δ1 σ' : Q) (v0 : Pos ratR ratO v) (v1 : ratO.le v ratR.one) (δ0 : Pos ratR ratO δ1)
    (δ1p : Pos ratR ratO (ratR.add ratR.one (ratR.neg δ1))) (hσ : ratO.le (ratR.mul (MeasLoss.sp κ n) (ratR.add ratR.one δ1)) (ratR.mul σ' (ratR.add ratR.one (ratR.neg δ1))))

include e0 d0 d1 m0 m1 em hp hpq hl l0 h3 hC hκ κ1 v0 v1 δ0 δ1p hσ in
/-- **the comparison with the allowed error as a power of the weight W₀ of the cut-off** -/
theorem mx_ex : ∃ C, Pos ratR ratO C ∧ ∀ W0, Pos ratR ratO W0 → ratO.le W0 ratR.one → ∀ t, ratO.le ratR.zero t → Pos ratR ratO (ratR.add ratR.one (ratR.neg (ratR.mul l (ratR.add ratR.one t)))) →
    ∃ (E0 a : Nat) (h : Q), ∀ (E : Nat) (w1 : Un ratR → Q) (l1 : List (Un ratR)), E0 ≤ E → (∀ u, ratO.le ratR.zero (w1 u)) → I ratR w1 l1 (fun _ => ratR.one) = ratR.one →
      (∀ f, Pd E f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f) →
      ∃ b c, ratO.le ratR.zero b ∧ ratO.le ratR.zero c ∧ ∀ (X : Type) (u : X → Q) (lx : List X), (∀ x, ratO.le ratR.zero (u x)) → I ratR u lx (fun _ => ratR.one) = ratR.one →
        ∀ (V : X × Cf ratR n → X × Cf ratR n → Q) (g : X × Cf ratR n → Q) (ε ε2 : Q), (∀ x y, ratO.le v (V x y) ∧ ratO.le (V x y) ratR.one) → U1 g →
        ratO.le W0 (I ratR (ww ratR u (wn w1 n)) (px (ln l1 n) lx) g) → ratO.le ratR.zero ε → ratO.le ratR.zero ε2 → (∀ x, Al η n x.2 ∨ ratO.le (g x) ε) → Mo (Dx X t n) ε2 g →
        (∀ y, Mo (Dx X t n) ε2 (fun x => V x y)) → (∀ x, Mo (Dx X t n) ε2 (V x)) → ratO.le (ratR.mul (ratR.mul e8 κ) (ratR.add ε (ratR.add ε2 (ratR.add ε2 ε2)))) (ratR.mul (PolyCut.pw ratR W0 ((m + 1) + (m + 1))) C) →
        MeasLoss.Un (ws ratR (ww ratR u (wn w1 n)) g) (px (ln l1 n) lx) V
          (UnNa.wc g (ww ratR u (wB (fun _ => b) n)) (fun z => (z.1, fB (gu η h) n z.2)) c) (px (lB (t3 (a * 8)) n) lx) (fun z => (z.1, fB (gu η h) n z.2)) σ' m := by
  have k0 := ratO.le_trans _ _ _ LimLe.one_pos.1 κ1
  obtain ⟨C, C0, hEn⟩ := en_ex κ e8 k0 GridAll.e80 n
  have dv := B2Box.pos_mul ratR ratO _ _ δ0 (pwp _ v0 ((m + 1) + (m + 1)))
  refine ⟨ratR.mul (ratR.mul δ1 (PolyCut.pw ratR v ((m + 1) + (m + 1)))) C, B2Box.pos_mul ratR ratO _ _ dv C0, fun W0 nW W1 t t0 ht => ?_⟩
  have pW := pwp _ nW ((m + 1) + (m + 1))
  have r0 := B2Box.pos_mul ratR ratO _ _ δ0 (pwp _ (B2Box.pos_mul ratR ratO _ _ v0 nW) ((m + 1) + (m + 1)))
  have he := hEn _ r0
  have ee : ratR.mul (PolyCut.pw ratR W0 ((m + 1) + (m + 1))) (ratR.mul (ratR.mul δ1 (PolyCut.pw ratR v ((m + 1) + (m + 1)))) C) = ratR.mul (ratR.mul δ1 (PolyCut.pw ratR (ratR.mul v W0) ((m + 1) + (m + 1)))) C := by
    rw [SmallVol.pw_mu]
    generalize PolyCut.pw ratR W0 ((m + 1) + (m + 1)) = x
    generalize PolyCut.pw ratR v ((m + 1) + (m + 1)) = y
    lib_ring
  have e10 := B2Box.pos_mul ratR ratO _ _ r0 C0
  rw [ee]
  generalize ratR.mul (ratR.mul δ1 (PolyCut.pw ratR (ratR.mul v W0) ((m + 1) + (m + 1)))) C = e1 at he e10 ⊢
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

end MixExp
#print axioms MixExp.en_ex
#print axioms MixExp.mx_ex
