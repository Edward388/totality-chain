/-
  ym/ChartGrid — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route c2, part 12): the slice of the box is compared
  with a grid in the 2 m small coordinates.
    Cmp        the conclusion of MixExp.mx_ex
    ch_un      **for the slice kernel in the chart and the cut-off of the plaquettes the exact sums over the 2 m coordinates are replaced by a
               finite grid near 0: MeasLoss.Un with the factor σ', the three holonomies are kept.  The degrees of the cut-off, the grid and
               the degree of the exact sums are chosen here in this order, and the cut-off keeps the kernel up to η'**
  Open after this: the comparison of the kernel on the grid with a product of modes.  σ' contains κ^(2 m) with its powers in the time, so the
  loss of the comparison still grows with the box.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.KerUni
import ym.MixExp
import ym.CutSharp
import ym.ChartSum
import ym.CutAvg
import ym.GqPoly

namespace ChartGrid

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
open NaProd (wB lB fB)
open PushProd (ww px)
open PowMod GridUn
open MixGrid (Dx)
open KerChart (emb Kc)
open KerCont (K0)
open SliceTree (Pb)

/-- the comparison for n links and the power k, with the allowed error C W₀^(2 k + 2) -/
def Cmp (η κ l v σ' : Q) (n k : Nat) : Prop := ∃ C, Pos ratR ratO C ∧ ∀ W0, Pos ratR ratO W0 → ratO.le W0 ratR.one → ∀ t, ratO.le ratR.zero t →
  Pos ratR ratO (ratR.add ratR.one (ratR.neg (ratR.mul l (ratR.add ratR.one t)))) →
    ∃ (E0 a : Nat) (h : Q), ∀ (E : Nat) (w1 : Un ratR → Q) (l1 : List (Un ratR)), E0 ≤ E → (∀ u, ratO.le ratR.zero (w1 u)) → I ratR w1 l1 (fun _ => ratR.one) = ratR.one →
      (∀ f, Pd E f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f) →
      ∃ b c, ratO.le ratR.zero b ∧ ratO.le ratR.zero c ∧ ∀ (X : Type) (u : X → Q) (lx : List X), (∀ x, ratO.le ratR.zero (u x)) → I ratR u lx (fun _ => ratR.one) = ratR.one →
        ∀ (V : X × Cf ratR n → X × Cf ratR n → Q) (g : X × Cf ratR n → Q) (ε ε2 : Q), (∀ x y, ratO.le v (V x y) ∧ ratO.le (V x y) ratR.one) → U1 g →
        ratO.le W0 (I ratR (ww ratR u (wn w1 n)) (px (ln l1 n) lx) g) → ratO.le ratR.zero ε → ratO.le ratR.zero ε2 → (∀ x, Al η n x.2 ∨ ratO.le (g x) ε) → Mo (Dx X t n) ε2 g →
        (∀ y, Mo (Dx X t n) ε2 (fun x => V x y)) → (∀ x, Mo (Dx X t n) ε2 (V x)) →
        ratO.le (ratR.mul (ratR.mul e8 κ) (ratR.add ε (ratR.add ε2 (ratR.add ε2 ε2)))) (ratR.mul (PolyCut.pw ratR W0 ((k + 1) + (k + 1))) C) →
        MeasLoss.Un (ws ratR (ww ratR u (wn w1 n)) g) (px (ln l1 n) lx) V
          (UnNa.wc g (ww ratR u (wB (fun _ => b) n)) (fun z => (z.1, fB (gu η h) n z.2)) c) (px (lB (t3 (a * 8)) n) lx) (fun z => (z.1, fB (gu η h) n z.2)) σ' k

/-- the number 1/2 without its value -/
theorem half_ex : ∃ h : Q, Pos ratR ratO h ∧ ratO.le h ratR.one ∧ ratR.add h h = ratR.one := by
  have k : ∀ h : Q, ratO.le ratR.zero h → ratR.add h h = ratR.one → Pos ratR ratO h ∧ ratO.le h ratR.one ∧ ratR.add h h = ratR.one := fun h h0 e =>
    ⟨⟨h0, fun z => by
      rw [z] at e
      exact LimLe.one_pos.2 (e.symm.trans (by lib_ring))⟩, of_cert ratR ratO _ _ _ h0 (by
      rw [← e]
      lib_ring), e⟩
  exact ⟨WedgeLoss.hf, k _ StepPair.hf_nn WedgeLoss.hf2⟩

/-- the sum of the errors -/
theorem numL (A i C W ε e : Q) (A0 : ratO.le ratR.zero A) (di : ratR.mul (ratR.add ratR.one (ratR.add A A)) i = ratR.one) (c0 : ratO.le ratR.zero (ratR.mul (ratR.mul C i) W))
    (h : ratO.le ε (ratR.mul (ratR.mul C i) W)) (h3 : ratR.mul (ratR.add ratR.one (ratR.add ratR.one ratR.one)) e = ratR.mul (ratR.mul C i) W) :
    ratO.le (ratR.mul A (ratR.add ε (ratR.add e (ratR.add e e)))) (ratR.mul W C) := by
  have a := ratO.mul_nonneg _ _ A0 (to_sub ratR ratO _ _ h)
  have e1 : ratR.add e (ratR.add e e) = ratR.mul (ratR.mul C i) W := (by lib_ring : ratR.add e (ratR.add e e) = ratR.mul (ratR.add ratR.one (ratR.add ratR.one ratR.one)) e).trans h3
  have e2 : ratR.mul W C = ratR.mul (ratR.mul W C) (ratR.mul (ratR.add ratR.one (ratR.add A A)) i) := by
    rw [di]
    lib_ring
  rw [e1, e2]
  exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ a c0) (by lib_ring)

section
variable (q m v : Nat) (hV : (BoxKer.cu (q + 1)).1 * (BoxKer.cu (q + 1)).2.1 * (BoxKer.cu (q + 1)).2.2 = m + 1) (s t : Nat → Nat) (T0 : GaugeFix.Tree v m s t)
  (a b : Q) (L : List Nat) (N : Nat) (hP : ∀ p, p ∈ Pb (BoxKer.cu (q + 1)) m → GaugeAct.Cl (m + m + 3 + m) s t p)
  (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b) (bn : b ≠ ratR.zero)
  (r : Q) (r0 : ratO.le ratR.zero r) (d : Nat) (hr : ratO.le (ratR.add (cN ratR (d + 1)) (cN ratR (d + 1))) (ratR.mul b r))
  (η : Q) (η0 : ratO.le ratR.zero η) (η1 : ratO.le η ratR.one) (hη : ratO.le (ratR.mul (cN ratR (FibFlat.Nf q * FibFlat.Nf q)) r) (ratR.mul η η))
  (ρ : Q) (ρ0 : Pos ratR ratO ρ) (hρ : ratO.le (ratR.mul ρ (ratR.add (cN ratR (Pb (BoxKer.cu (q + 1)) m).length) (cN ratR (Pb (BoxKer.cu (q + 1)) m).length))) ratR.one)
  (e1 e2 : Q) (e10 : ratO.le ratR.zero e1) (e12 : Pos ratR ratO (ratR.add e2 (ratR.neg e1))) (hρ2 : ratO.le (ratR.mul ρ e2) ratR.one) (he : ratO.le (ratR.mul b e2) (cN ratR (d + 1)))
  (κ l σ' η' : Q) (k : Nat) (k0 : ratO.le ratR.zero κ) (hl : ratR.add l l = ratR.one) (l0 : ratO.le ratR.zero l) (d0 : Pos ratR ratO η')

include hV T0 hP a0 b0 bn r0 hr η0 η1 hη ρ0 hρ e10 e12 hρ2 he k0 hl l0 d0 in
/-- **the slice and the grid** -/
theorem ch_un (H : Cmp η κ l (invQ (K0 a b L (Pb (BoxKer.cu (q + 1)) m) N)) σ' (m + m) k) :
    ∃ M M' : Nat, ratO.le (PolyCut.pw ratR (ratR.add ratR.one (ratR.neg (PolyCut.pw ratR (ratR.add ratR.one (ratR.neg (ratR.mul ρ e1))) M))) (M' + 1)) η' ∧
    ∃ (E0 ag : Nat) (hg : Q), ∀ (E : Nat) (w1 : Un ratR → Q) (l1 : List (Un ratR)), E0 ≤ E → (∀ u, ratO.le ratR.zero (w1 u)) → GaussSum.sm ratR w1 l1 = ratR.one →
      (∀ f, Pd E f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f) → ChiExp.Exa w1 l1 E →
      ∃ bg cg, ratO.le ratR.zero bg ∧ ratO.le ratR.zero cg ∧
        MeasLoss.Un (ws ratR (ChartSum.uw w1 m) (fun z => PolySg.gq (m + m + 3 + m) (Pb (BoxKer.cu (q + 1)) m) ρ M (M' + 1) (emb q m z))) (ChartSum.ul l1 m)
          (Kc q m v s t a b L (Pb (BoxKer.cu (q + 1)) m) N w1 l1)
          (UnNa.wc (fun z => PolySg.gq (m + m + 3 + m) (Pb (BoxKer.cu (q + 1)) m) ρ M (M' + 1) (emb q m z)) (ww ratR (wn w1 3) (wB (fun _ => bg) (m + m))) (fun z => (z.1, fB (gu η hg) (m + m) z.2)) cg)
          (px (lB (t3 (ag * 8)) (m + m)) (ln l1 3)) (fun z => (z.1, fB (gu η hg) (m + m) z.2)) σ' k := by
  obtain ⟨C, C0, H⟩ := H
  have e80 := GridAll.e80
  generalize e8 = e8 at H e80
  have A0 : ratO.le ratR.zero (ratR.mul e8 κ) := ratO.mul_nonneg _ _ e80 k0
  have Dp : Pos ratR ratO (ratR.add ratR.one (ratR.add (ratR.mul e8 κ) (ratR.mul e8 κ))) := BallMass.pos_up _ _ LimLe.one_pos
    (of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ A0 A0) (by
      generalize ratR.mul e8 κ = x
      lib_ring))
  have i0 := SphPos.inv_pos _ Dp
  have i1 : ratR.mul (ratR.add ratR.one (ratR.add (ratR.mul e8 κ) (ratR.mul e8 κ))) (invQ (ratR.add ratR.one (ratR.add (ratR.mul e8 κ) (ratR.mul e8 κ)))) = ratR.one := LibRat.mul_invQ _ Dp.2
  generalize invQ (ratR.add ratR.one (ratR.add (ratR.mul e8 κ) (ratR.mul e8 κ))) = i at i0 i1
  have K0p := B2Box.pos_mul ratR ratO _ _ C0 i0
  have ru : Pos ratR ratO (ratR.add (ratR.add ratR.one (ratR.neg (ratR.mul ρ e1))) (ratR.neg (ratR.add ratR.one (ratR.neg (ratR.mul ρ e2))))) := by
    have x := B2Box.pos_mul ratR ratO _ _ ρ0 e12
    have e : ratR.mul ρ (ratR.add e2 (ratR.neg e1)) = ratR.add (ratR.add ratR.one (ratR.neg (ratR.mul ρ e1))) (ratR.neg (ratR.add ratR.one (ratR.neg (ratR.mul ρ e2)))) := by lib_ring
    rw [e] at x
    exact x
  have u1 : ratO.le (ratR.add ratR.one (ratR.neg (ratR.mul ρ e1))) ratR.one := of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ ρ0.1 e10) (by lib_ring)
  obtain ⟨hf, hp, h1, hf2⟩ := half_ex
  obtain ⟨M, M', W0, w00, w01, c1, c2, hI⟩ := CutSharp.pick2 _ _ (to_sub ratR ratO _ _ hρ2) ru u1 (m + m + 3 + m) ((k + 1) + (k + 1)) _ hf η' K0p hp h1 d0
  refine ⟨M, M', c1, ?_⟩
  have Wp := PolyGeo.pwp _ w00 ((k + 1) + (k + 1))
  have Kp := B2Box.pos_mul ratR ratO _ _ K0p Wp
  have three : Pos ratR ratO (ratR.add ratR.one (ratR.add ratR.one ratR.one)) := BallMass.pos_up _ _ LimLe.one_pos (of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ one_nn one_nn) (by lib_ring))
  obtain ⟨ε2, ε20, h3⟩ := LinkCont.prt _ _ three Kp
  obtain ⟨θ, t0, t1, mg, mk⟩ := KerUni.kcu q m v s t a b L (Pb (BoxKer.cu (q + 1)) m) N ρ M (M' + 1) ε2 ε20
  have lp : Pos ratR ratO l := ⟨l0, fun h => by
    rw [h] at hl
    exact LimLe.one_pos.2 (hl.symm.trans (by lib_ring))⟩
  have tl : Pos ratR ratO (ratR.add ratR.one (ratR.neg (ratR.mul l (ratR.add ratR.one θ)))) := by
    have x := B2Box.pos_mul ratR ratO _ _ lp t1
    have e : ratR.mul l (ratR.add ratR.one (ratR.neg θ)) = ratR.add (ratR.add l l) (ratR.neg (ratR.mul l (ratR.add ratR.one θ))) := by lib_ring
    rw [e, hl] at x
    exact x
  obtain ⟨E0, ag, hg, G⟩ := H W0 w00 w01 θ t0 tl
  refine ⟨E0 + (GqPoly.dk (GqPoly.dk 4 M) (M' + 1) + (CutMass.kk M + CutMass.kk M)), ag, hg, fun E w1 l1 hE w0 w11 hq hx => ?_⟩
  have I1 : I ratR w1 l1 (fun _ => ratR.one) = ratR.one := (CutMass.I_o w1 l1).trans w11
  obtain ⟨bg, cg, b1, c3, G⟩ := G E w1 l1 (Nat.le_trans (Nat.le_add_right _ _) hE) w0 I1 hq
  refine ⟨bg, cg, b1, c3, ?_⟩
  obtain ⟨u0, uu⟩ := NaProd.un_n w1 l1 3 w0 I1
  obtain ⟨_, _, vb, _⟩ := KerChart.kc q m v s t a b L (Pb (BoxKer.cu (q + 1)) m) N w1 l1 a0 b0 w0 I1 ρ M (M' + 1)
  obtain ⟨ma, mb⟩ := mk w1 l1 w0 I1
  have mass := CutMass.mass_h hf hp.1 hf2 w1 l1 w0 w11 E hx (m + m + 3 + m) (Pb (BoxKer.cu (q + 1)) m) ρ ρ0.1 hρ M M' (Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _)) hE)
  have wW := hI _ mass
  rw [ChartSum.ch_sum w1 l1 w11 E hq q m v s t T0 (PolySg.gq (m + m + 3 + m) (Pb (BoxKer.cu (q + 1)) m) ρ M (M' + 1))
    (PolyMap.pn_le _ E (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _)) hE) _ _ (GqPoly.gq_pn (m + m + 3 + m) (Pb (BoxKer.cu (q + 1)) m) ρ M (M' + 1)))
    (CutAvg.gq_ga (m + m + 3 + m) v s t (Pb (BoxKer.cu (q + 1)) m) hP ρ M (M' + 1))] at wW
  exact G (Cf ratR 3) (wn w1 3) (ln l1 3) u0 uu (Kc q m v s t a b L (Pb (BoxKer.cu (q + 1)) m) N w1 l1) (fun z => PolySg.gq (m + m + 3 + m) (Pb (BoxKer.cu (q + 1)) m) ρ M (M' + 1) (emb q m z))
    _ ε2 vb (fun z => ⟨PolySg.gq_nn _ _ ρ ρ0.1 hρ M (M' + 1) _, PolySg.gq_le1 _ _ ρ ρ0.1 hρ M (M' + 1) _⟩) wW
    (ratO.mul_nonneg _ _ (BallMass.cn0 (M' + 1)) (BallMass.pw_nn _ (to_sub ratR ratO _ _ hρ2) M)) ε20.1
    (fun z => KerChart.kc_gs q m hV b r b0 bn r0 d hr η η0 η1 hη ρ ρ0.1 hρ M (M' + 1) e2 _ he (ratO.le_refl _) z) mg ma mb
    (numL _ i C _ _ ε2 A0 i1 Kp.1 c2 h3)
end

end ChartGrid
#print axioms ChartGrid.half_ex
#print axioms ChartGrid.numL
#print axioms ChartGrid.ch_un
