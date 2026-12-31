/-
  ym/CutSharp — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route c2, part 10): both conditions on the cut-off with
  the same degrees.
  The condition M ρ e₁ ≤ θ < 1 of ym/PolySg (pcut) bounds M, but the degree M of ym/CutPick grows with the logarithm of the bound of the kernel.
  With the exact form 1 − g = (1 − (1 − ρ E)^M)^(M') no bound of M is needed, only e₁ < e₂.
    pcut2    PolySg.pcut under the condition (1 − (1 − ρ e₁)^M)^(M') ≤ η'
    flo      a natural number between X and X + 1
    pick2    **for 0 ≤ r < u ≤ 1, δ > 0, K > 0 there are M, M' and W₀ > 0 with (1 − u^M)^(M'+1) ≤ δ, (M' + 1) r^M ≤ K W₀^p and W₀ below the
             weight of the cut-off** (as in CutPick.pick)
  Here u = 1 − ρ e₁, r = 1 − ρ e₂.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.ShiftCut
import ym.PolyCut
import ym.PolySg
import ym.CutPick

namespace CutSharp


open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec SheetSum RectStokes GaussSum CellLoss PathShift PathMean CellPair GroupMv PairCube CubeMono PolyInv SliceGp PushProd LinkInv PolyMap PolyLoss
open TwistGap hiding cs
open GaugeAct TrunStep SliceLoss SliceEnd BlockFib
open FlatStep (pl)
open SU2Char (cN)
open SliceCut (df ve_cut)
open PolySg (gq uq uq_nn uq_le1 gq_le1 gq_nn)

section
variable (n v : Nat) (s t : Nat → Nat) (a b : Q) (L : List Nat) (P : List (Nat × Nat × Nat × Nat))
  (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b) (N d : Nat) (hN : ratO.le (ratR.mul (cN ratR 8) (Mx a b L P)) (cN ratR (N + 1)))
variable (w1 : Un ratR → Q) (l1 : List (Un ratR)) (w0 : ∀ u, ratO.le ratR.zero (w1 u)) (w11 : sm ratR w1 l1 = ratR.one)
  (η : Q) (η0 : ratO.le ratR.zero η) (eη : ratR.mul (cN ratR (2 ^ d)) η = ratR.one)
variable (ρ : Q) (ρ0 : ratO.le ratR.zero ρ) (hρ : ratO.le (ratR.mul ρ (ratR.add (cN ratR P.length) (cN ratR P.length))) ratR.one) (M M' : Nat) (e1 η' : Q)
  (hu : ratO.le (ratR.mul ρ e1) ratR.one) (h1 : ratO.le (PolyCut.pw ratR (ratR.add ratR.one (ratR.neg (PolyCut.pw ratR (ratR.add ratR.one (ratR.neg (ratR.mul ρ e1))) M))) M') η') (hd : ratO.le (cN ratR (d + 1)) (ratR.mul b e1)) (h2 : ratO.le η η')

include a0 b0 hN w0 w11 η0 eη ρ0 hρ hu h1 hd h2 in
/-- **the kernel at a configuration which the polynomial weight does not keep** -/
theorem pcut2 (x y : Cf ratR n) : ratO.le (ratR.mul (ratR.add ratR.one (ratR.neg (gq n P ρ M M' x))) (Wt n v s t a b L P (N + (d + 1)) w1 l1 x y)) (ratR.mul η' (ExpGain.ex (N + (d + 1)) (ratR.add (Mx a b L P) (Mx a b L P)))) := by
  have W0 : ratO.le ratR.zero (Wt n v s t a b L P (N + (d + 1)) w1 l1 x y) := I_nn ratR ratO _ _ (wn_nn w1 w0 v) _ (fun h => ve_nn _ a b L P a0 b0 _ _ _)
  have WK : ratO.le (Wt n v s t a b L P (N + (d + 1)) w1 l1 x y) (ExpGain.ex (N + (d + 1)) (ratR.add (Mx a b L P) (Mx a b L P))) :=
    av_le (wn w1 v) (ln l1 v) (wn_one w1 l1 w11 v) (wn_nn w1 w0 v) _ _ (fun h => (SlicePath.ve_bd n a b L P a0 b0 (N + (d + 1)) x (ga v n s t h y)).2)
  have K00 := ratO.le_trans _ _ _ W0 WK
  have u0 := uq_nn n P ρ ρ0 hρ x
  have u1 := uq_le1 n P ρ ρ0 x
  have g0 : ratO.le ratR.zero (ratR.add ratR.one (ratR.neg (gq n P ρ M M' x))) := to_sub ratR ratO _ _ (gq_le1 n P ρ ρ0 hρ M M' x)
  cases ratO.le_total (df n P x) e1 with
  | inl h =>
    have uu : ratO.le (ratR.add ratR.one (ratR.neg (ratR.mul ρ e1))) (uq n P ρ x) := by
      refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ ρ0 (to_sub ratR ratO _ _ h)) ?_
      unfold uq
      generalize df n P x = e
      lib_ring
    have p1 := PolyCut.pw_mo ratR ratO one_nn _ _ (to_sub ratR ratO _ _ hu) uu M
    have p2 : ratO.le (ratR.add ratR.one (ratR.neg (PolyCut.pw ratR (uq n P ρ x) M))) (ratR.add ratR.one (ratR.neg (PolyCut.pw ratR (ratR.add ratR.one (ratR.neg (ratR.mul ρ e1))) M))) :=
      of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ p1) (by
        generalize PolyCut.pw ratR (uq n P ρ x) M = s
        generalize PolyCut.pw ratR (ratR.add ratR.one (ratR.neg (ratR.mul ρ e1))) M = t
        lib_ring)
    have pm := PolyCut.pw_mo ratR ratO one_nn _ _ (to_sub ratR ratO _ _ (PolyCut.pw_le1 ratR ratO one_nn _ u0 u1 M)) p2 M'
    have ql : ratO.le (ratR.add ratR.one (ratR.neg (gq n P ρ M M' x))) (PolyCut.pw ratR (ratR.add ratR.one (ratR.neg (PolyCut.pw ratR (uq n P ρ x) M))) M') := by
      refine R2aAbs.leq ratR ratO _ _ ?_
      show ratR.add ratR.one (ratR.neg (ratR.add ratR.one (ratR.neg (PolyCut.pw ratR (ratR.add ratR.one (ratR.neg (PolyCut.pw ratR (uq n P ρ x) M))) M')))) = _
      generalize PolyCut.pw ratR (ratR.add ratR.one (ratR.neg (PolyCut.pw ratR (uq n P ρ x) M))) M' = s
      lib_ring
    exact PlaqMove.mul_sq ratR ratO _ _ _ _ g0 K00 (ratO.le_trans _ _ _ ql (ratO.le_trans _ _ _ pm h1)) WK
  | inr h =>
    have hb : ratO.le (cN ratR (d + 1)) (ratR.mul b (df n P x)) := ratO.le_trans _ _ _ hd (ExpProdTail.mul_le_l ratR ratO b b0 h)
    have z : ratO.le (Wt n v s t a b L P (N + (d + 1)) w1 l1 x y) (ratR.mul η (ExpGain.ex (N + (d + 1)) (ratR.add (Mx a b L P) (Mx a b L P)))) :=
      av_le (wn w1 v) (ln l1 v) (wn_one w1 l1 w11 v) (wn_nn w1 w0 v) _ _ (fun g => by
        refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) (ExpProdTail.mul_le_l ratR ratO η η0 (ve_cut n a b P L a0 b0 N d hN x (ga v n s t g y) hb))
        rw [← ratR.mul_assoc, ratR.mul_comm η, eη, ratR.one_mul])
    have gl : ratO.le (ratR.add ratR.one (ratR.neg (gq n P ρ M M' x))) ratR.one := by
      refine of_cert ratR ratO _ _ _ (gq_nn n P ρ ρ0 hρ M M' x) ?_
      generalize gq n P ρ M M' x = r
      lib_ring
    have m := PlaqMove.mul_sq ratR ratO _ _ _ _ g0 (ratO.mul_nonneg _ _ η0 K00) gl z
    refine ratO.le_trans _ _ _ m (of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ h2) K00) ?_)
    generalize (ExpGain.ex (N + (d + 1)) (ratR.add (Mx a b L P) (Mx a b L P))) = k
    lib_ring
end

/-! ## the degrees -/

section
open YMChain (Pos)
open CutMass (cM)

/-- a natural number between X and X + 1 -/
theorem flo (X : Q) (h0 : ratO.le ratR.zero X) : ∀ N, ratO.le X (cN ratR N) → ∃ k, ratO.le X (cN ratR (k + 1)) ∧ ratO.le (cN ratR (k + 1)) (ratR.add X ratR.one)
  | 0, h => ⟨0, ratO.le_trans _ _ _ h (BallMass.cn0 1), of_cert ratR ratO _ _ _ h0 (by
      show ratR.add (ratR.add X ratR.one) (ratR.neg (ratR.add ratR.one ratR.zero)) = X
      lib_ring)⟩
  | N + 1, h => by
    cases ratO.le_total X (cN ratR N) with
    | inl l => exact flo X h0 N l
    | inr l => exact ⟨N, h, of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ l) (by
        show ratR.add (ratR.add X ratR.one) (ratR.neg (ratR.add ratR.one (cN ratR N))) = _
        lib_ring)⟩

theorem arch (X : Q) : ∃ N, ratO.le X (cN ratR N) := by
  obtain ⟨n, _, hn⟩ := GridAll.ar X ratR.one LimLe.one_pos
  exact ⟨n, ratO.le_trans _ _ _ hn (R2aAbs.leq ratR ratO _ _ (by
    generalize cN ratR n = c
    lib_ring))⟩

/-- the two conditions from the ratio g of r and u -/
theorem two_c (δ i x g s c t B : Q) (d0 : ratO.le ratR.zero δ) (hi : ratR.mul (ratR.mul δ x) i = ratR.one) (x0 : ratO.le ratR.zero x) (x1 : ratO.le x ratR.one)
    (g0 : ratO.le ratR.zero g) (hs : s = ratR.mul g x) (hc : ratO.le i c) (hc' : ratO.le c (ratR.add i ratR.one)) (t0 : ratO.le ratR.zero t)
    (ht : ratO.le (ratR.mul (ratR.add ratR.one (ratR.mul c x)) t) ratR.one) (j : Q) (hj : ratR.mul δ j = ratR.one) (hB : ratO.le (ratR.add j ratR.one) B) :
    ratO.le t δ ∧ ratO.le (ratR.mul c s) (ratR.mul B g) := by
  constructor
  · have a := ratO.mul_nonneg _ _ d0 (to_sub ratR ratO _ _ ht)
    have b := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ d0 x0) (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ hc) t0)
    have d := ratO.mul_nonneg _ _ d0 t0
    have e : ratR.mul (ratR.mul δ x) (ratR.mul (ratR.add c (ratR.neg i)) t) = ratR.add (ratR.mul (ratR.mul δ x) (ratR.mul c t)) (ratR.neg (ratR.mul (ratR.mul (ratR.mul δ x) i) t)) := by lib_ring
    rw [e, hi] at b
    exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ a b) d) (by lib_ring)
  · rw [hs]
    have ix : ratR.mul i x = j := by
      have e : ratR.mul i x = ratR.mul (ratR.mul i x) (ratR.mul δ j) := by
        rw [hj]
        lib_ring
      have e' : ratR.mul (ratR.mul i x) (ratR.mul δ j) = ratR.mul (ratR.mul (ratR.mul δ x) i) j := by lib_ring
      rw [e, e', hi, ratR.one_mul]
    have a := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ g0 x0) (to_sub ratR ratO _ _ hc')
    have b := ratO.mul_nonneg _ _ g0 (to_sub ratR ratO _ _ x1)
    have d := ratO.mul_nonneg _ _ g0 (to_sub ratR ratO _ _ hB)
    rw [← ix] at d
    exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ a b) d) (by lib_ring)

/-- **the degrees and the weight for both conditions** -/
theorem pick2 (r u : Q) (r0 : ratO.le ratR.zero r) (ru : Pos ratR ratO (ratR.add u (ratR.neg r))) (u1 : ratO.le u ratR.one) (n p : Nat) (K h δ : Q) (hK : Pos ratR ratO K)
    (h0 : Pos ratR ratO h) (h1 : ratO.le h ratR.one) (d0 : Pos ratR ratO δ) :
    ∃ (M M' : Nat) (W0 : Q), Pos ratR ratO W0 ∧ ratO.le W0 ratR.one ∧ ratO.le (PolyCut.pw ratR (ratR.add ratR.one (ratR.neg (PolyCut.pw ratR u M))) (M' + 1)) δ ∧
      ratO.le (ratR.mul (cN ratR (M' + 1)) (PolyCut.pw ratR r M)) (ratR.mul K (PolyCut.pw ratR W0 p)) ∧
      ∀ I : Q, ratO.le h (ratR.mul (PolyCut.pw ratR (cM M) n) I) → ratO.le W0 I := by
  have up : Pos ratR ratO u := BallMass.pos_up _ _ ru (of_cert ratR ratO _ _ _ r0 (by lib_ring))
  have i0 := SphPos.inv_pos _ up
  have i1 : ratR.mul u (invQ u) = ratR.one := LibRat.mul_invQ _ up.2
  have j0 := SphPos.inv_pos _ d0
  have j1 : ratR.mul δ (invQ δ) = ratR.one := LibRat.mul_invQ _ d0.2
  obtain ⟨N0, hN0⟩ := arch (ratR.add (invQ δ) ratR.one)
  have hB : ratO.le (ratR.add (invQ δ) ratR.one) (cN ratR (N0 + 1)) := ratO.le_trans _ _ _ hN0 (BallMass.cn_mo (Nat.le_succ N0))
  have g0 := ratO.mul_nonneg _ _ r0 i0.1
  have g1 : Pos ratR ratO (ratR.add ratR.one (ratR.neg (ratR.mul r (invQ u)))) := by
    have a := B2Box.pos_mul ratR ratO _ _ ru i0
    have e : ratR.mul (ratR.add u (ratR.neg r)) (invQ u) = ratR.add (ratR.mul u (invQ u)) (ratR.neg (ratR.mul r (invQ u))) := by lib_ring
    rw [e, i1] at a
    exact a
  obtain ⟨M, W0, w0, w1, hM, hI⟩ := CutPick.pick (ratR.mul r (invQ u)) g0 g1 n p N0 K h hK h0 h1
  have x0 := PolyGeo.pwp u up M
  have x1 := BallMass.pw_l1 u up.1 u1 M
  have dx := B2Box.pos_mul ratR ratO _ _ d0 x0
  have k0 := SphPos.inv_pos _ dx
  have k1 : ratR.mul (ratR.mul δ (PolyCut.pw ratR u M)) (invQ (ratR.mul δ (PolyCut.pw ratR u M))) = ratR.one := LibRat.mul_invQ _ dx.2
  obtain ⟨N1, hN1⟩ := arch (invQ (ratR.mul δ (PolyCut.pw ratR u M)))
  obtain ⟨M', c1, c2⟩ := flo _ k0.1 N1 hN1
  have y0 := to_sub ratR ratO _ _ x1
  have y1 : ratO.le (ratR.add ratR.one (ratR.neg (PolyCut.pw ratR u M))) ratR.one := of_cert ratR ratO _ _ _ x0.1 (by
    generalize PolyCut.pw ratR u M = x
    lib_ring)
  have b := PolyGeo.ber _ y0 y1 (M' + 1)
  have e1 : ratR.add ratR.one (ratR.neg (ratR.add ratR.one (ratR.neg (PolyCut.pw ratR u M)))) = PolyCut.pw ratR u M := by
    generalize PolyCut.pw ratR u M = x
    lib_ring
  rw [e1] at b
  have hs : PolyCut.pw ratR r M = ratR.mul (PolyCut.pw ratR (ratR.mul r (invQ u)) M) (PolyCut.pw ratR u M) := by
    rw [← SmallVol.pw_mu]
    refine congrArg (fun z => PolyCut.pw ratR z M) ?_
    have e : ratR.mul (ratR.mul r (invQ u)) u = ratR.mul r (ratR.mul u (invQ u)) := by lib_ring
    rw [e, i1]
    lib_ring
  obtain ⟨t1, t2⟩ := two_c δ _ (PolyCut.pw ratR u M) (PolyCut.pw ratR (ratR.mul r (invQ u)) M) (PolyCut.pw ratR r M) (cN ratR (M' + 1)) _ (cN ratR (N0 + 1)) d0.1 k1 x0.1 x1
    (BallMass.pw_nn _ g0 M) hs c1 c2 (BallMass.pw_nn _ y0 (M' + 1)) b _ j1 hB
  exact ⟨M, M', W0, w0, w1, t1, ratO.le_trans _ _ _ t2 hM, hI⟩
end

end CutSharp
#print axioms CutSharp.pcut2
#print axioms CutSharp.flo
#print axioms CutSharp.arch
#print axioms CutSharp.two_c
#print axioms CutSharp.pick2
