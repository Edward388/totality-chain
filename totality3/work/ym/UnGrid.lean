/-
  ym/UnGrid — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, part 31): ym/MeasLoss.Un for the Haar sum over n links
  and a grid in the coordinates of Cayley, with conditions on the kernel only.
    wB_nn      the weight on the grid is not negative
    un_gr      **given κ (the change of the density on the small set), n, the power m, lower bounds v for the kernel and W₀ for the mass of the
               cut-off, and δ₁ > 0, there is e₁ > 0 such that for every t < 1 there are a degree and a grid with: for every exact sum of that
               degree, every kernel v ≤ V ≤ 1 and cut-off 0 ≤ g ≤ 1 which change by at most ε₂ under Dn t, g ≤ ε outside the small set,
               8 κ (ε + 3 ε₂) ≤ e₁, the two weighted sums satisfy Un up to σ', κ^n (1 + δ₁) ≤ σ' (1 − δ₁)**
  The loss σ'^(2(m+1)) is about κ^(2n(m+1)).  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.GridUn

namespace UnGrid

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open SU2Char (cN)
open GridCmp GridBump BumpIn GridCount BumpPick GridBe GridCnt GridPt GridCon GridIv LinkNr
open YMChain (Pos)
open CubeMono (I)
open LargeCut (ws)
open SliceGp (Un unG Cf)
open PolyInv (Ri Li)
open LinkInv (Pd wn ln)
open NaProd (wB lB fB Bn En)
open PowMod GridUn

theorem wB_nn {B : Type} (w' : B → Q) (w0 : ∀ y, ratO.le ratR.zero (w' y)) : ∀ n (z : Bn B n), ratO.le ratR.zero (wB w' n z)
  | 0, _ => LimLe.one_pos.1
  | n + 1, z => ratO.mul_nonneg _ _ (w0 z.1) (wB_nn w' w0 n z.2)

theorem pwp (u : Q) (u0 : Pos ratR ratO u) : ∀ n, Pos ratR ratO (PolyCut.pw ratR u n)
  | 0 => LimLe.one_pos
  | n + 1 => B2Box.pos_mul ratR ratO _ _ u0 (pwp u u0 n)

section
variable (η δ μ l C1 κ : Q) (p q : Nat) (e0 : Pos ratR ratO η) (d0 : Pos ratR ratO δ) (d1 : Pos ratR ratO (ratR.add ratR.one (ratR.neg δ))) (m0 : ratO.le ratR.zero μ)
    (m1 : ratO.le (ratR.mul μ (ratR.add ratR.one (rr η))) ratR.one) (em : ratR.mul μ (cN ratR q) = cN ratR p) (hp : 1 ≤ p) (hpq : p ≤ q)
    (hl : ratR.add l l = ratR.one) (l0 : ratO.le ratR.zero l)
    (h3 : ratO.le (ratR.add (ratR.add (ratR.mul (D8 η) (D8 η)) (ratR.mul (D8 η) (D8 η))) (ratR.mul (D8 η) (D8 η))) ratR.one)
    (hC : cu p C1 = cu q (ratR.add ratR.one (ratR.add δ (ratR.add δ δ)))) (hκ : ratO.le C1 (ratR.mul κ (ratR.add ratR.one (ratR.neg δ)))) (κ1 : ratO.le ratR.one κ)
    (n m : Nat) (v W0 δ1 σ' : Q) (v0 : Pos ratR ratO v) (nW : Pos ratR ratO W0) (W1 : ratO.le W0 ratR.one) (v1 : ratO.le v ratR.one) (δ0 : Pos ratR ratO δ1)
    (δ1p : Pos ratR ratO (ratR.add ratR.one (ratR.neg δ1))) (hσ : ratO.le (ratR.mul (MeasLoss.sp κ n) (ratR.add ratR.one δ1)) (ratR.mul σ' (ratR.add ratR.one (ratR.neg δ1))))

include e0 d0 d1 m0 m1 em hp hpq hl l0 h3 hC hκ κ1 v0 nW W1 v1 δ0 δ1p hσ in
/-- **n links, conditions on the kernel only** -/
theorem un_gr : ∃ e1, Pos ratR ratO e1 ∧ ∀ t, ratO.le ratR.zero t → Pos ratR ratO (ratR.add ratR.one (ratR.neg (ratR.mul l (ratR.add ratR.one t)))) →
    ∃ (E0 a : Nat) (h : Q), ∀ (E : Nat) (w1 : Un ratR → Q) (l1 : List (Un ratR)), E0 ≤ E → (∀ u, ratO.le ratR.zero (w1 u)) → I ratR w1 l1 (fun _ => ratR.one) = ratR.one →
      (∀ f, Pd E f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f) →
      ∃ b c, ratO.le ratR.zero b ∧ ratO.le ratR.zero c ∧ ∀ (V : Cf ratR n → Cf ratR n → Q) (g : Cf ratR n → Q) (ε ε2 : Q), (∀ x y, ratO.le v (V x y) ∧ ratO.le (V x y) ratR.one) → U1 g →
        ratO.le W0 (I ratR (wn w1 n) (ln l1 n) g) → ratO.le ratR.zero ε → ratO.le ratR.zero ε2 → (∀ x, Al η n x ∨ ratO.le (g x) ε) → Mo (Dn t n) ε2 g →
        (∀ y, Mo (Dn t n) ε2 (fun x => V x y)) → (∀ x, Mo (Dn t n) ε2 (V x)) → ratO.le (ratR.mul (ratR.mul e8 κ) (ratR.add ε (ratR.add ε2 (ratR.add ε2 ε2)))) e1 →
        MeasLoss.Un (ws ratR (wn w1 n) g) (ln l1 n) V (UnNa.wc g (wB (fun _ => b) n) (fB (gu η h) n) c) (lB (t3 (a * 8)) n) (fB (gu η h) n) σ' m := by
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
  refine ⟨b, invQ (ratR.add ratR.one δ1), b0, (SphPos.inv_pos _ dp).1, fun V g ε ε2 hV g1 hW ε0 ε20 gs gm Va Vb hs => ?_⟩
  have V1 : ∀ x y, ratO.le ratR.zero (V x y) ∧ ratO.le (V x y) ratR.one := fun x y => ⟨ratO.le_trans _ _ _ v0.1 (hV x y).1, (hV x y).2⟩
  have e3 := nn_add ratR ratO _ _ ε20 (nn_add ratR ratO _ _ ε20 ε20)
  have N := ns_mo n (wn w1 n) (ln l1 n) (wB (fun _ => b) n) (lB (t3 (a * 8)) n) (fB (gu η h) n) wn0 wn1 V V1 g g1 η t ε ε2 _ _ ε20 gs gm Va Vb
    (fun G G0 GF hG => hb n G ε _ G0 GF ε0 e3 hG) m
  refine UnNa.un_na (wn w1 n) (ln l1 n) V g (wB (fun _ => b) n) (lB (t3 (a * 8)) n) (fB (gu η h) n) wn0 (fun x => (g1 x).1) v W0 v0.1 (fun x y => (hV x y).1) nW.1 hW
    _ _ δ1 _ σ' m N ?_ ?_ δ0.1 (he _ ?_) hc (SphPos.inv_pos _ dp).1 δ1p hσ (wB_nn _ (fun _ => b0) n)
  · exact of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ v0.1 (to_sub ratR ratO _ _ W1)) (by lib_ring)
  · exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ v0.1 (to_sub ratR ratO _ _ W1)) (to_sub ratR ratO _ _ v1)) (by lib_ring)
  · exact of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ hs) (by
      generalize e8 = u
      lib_ring)
end

end UnGrid
#print axioms UnGrid.wB_nn
#print axioms UnGrid.pwp
#print axioms UnGrid.un_gr
