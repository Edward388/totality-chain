/-
  ym/FibCut — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route c1, part 2): in the fibre over holonomies near 1
  the polynomial cut-off of the plaquettes is a cut-off around one point.
    sm_of    a unit quaternion of defect at most η² ≤ 1 lies in the small set GridCon.Sm η of the coordinates of Cayley
    al_of    so a configuration of n links with these defects lies in GridUn.Al η
    gq_sm    the polynomial weight g of ym/PolySg is at most ε where the plaquette energy is at least e₂, if M' (1 − ρ e₂)^M ≤ ε
    gs       **for a configuration y of the fibre at x, x a product of at most c factors of defect at most s: y is in the small set or
             g(pt3 x y) ≤ ε**, when (Nn q c)² s ≤ η², 2 (d + 1) ≤ b s and b e₂ ≤ d + 1: the condition of ym/UnGrid on the cut-off
    num      **M, M' and e₁ > 0 exist with this condition and with the conditions of PolySg.pcut**, by which the configurations which are
             dropped have a small kernel; ym/CutNo shows that both together are impossible on the whole slice
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.FibNear
import ym.UnGrid
import ym.PolySg
import ym.MKDecFlow
import ym.CorrTr

namespace FibCut

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open YMChain (Pos)
open TwistGap (H4 V3 qn nr dot)
open SliceGp (Cf Un vl vl_un)
open SU2Char (cN)
open BoxKer (cu)
open SliceTree (Pb)
open RadMom (ab ab_mul ab_le)
open GridUn (Al)

/-! ## the small set -/

/-- one coordinate -/
theorem co1 (j v η : Q) (η0 : ratO.le ratR.zero η) (j0 : ratO.le ratR.zero j) (j1 : ratO.le j ratR.one) (h : ratO.le (ratR.mul v v) (ratR.mul η η)) :
    ab ratR ratO (ratR.mul j v) (ratR.add η η) := by
  refine ab_le ratR ratO _ _ _ (ab_mul ratR ratO j v η j0 (CorrTr.ab_sq v η η0 h)) ?_
  exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ η0 (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ j1) η0)) (by lib_ring)

theorem sm_of (x : H4 Q) (ux : qn ratR x = ratR.one) (η : Q) (η0 : ratO.le ratR.zero η) (η1 : ratO.le η ratR.one)
    (h : ratO.le (SheetSum.df ratR x) (ratR.mul η η)) : GridCon.Sm η x := by
  rw [SheetSum.df_unit ratR x ux] at h
  have h0 := (TrunStep.wb x ux).2
  have hs := to_sub ratR ratO _ _ h
  have he : ratO.le ratR.zero (ratR.add ratR.one (ratR.neg (ratR.mul η η))) :=
by
    have a := nn_add ratR ratO _ _ (to_sub ratR ratO _ _ η1) (ratO.mul_nonneg _ _ η0 (to_sub ratR ratO _ _ η1))
    exact of_cert ratR ratO _ _ _ a (by lib_ring)
  have w0 : ratO.le ratR.zero x.w := of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ hs he) h0) (by lib_ring)
  have p1 : ratO.le ratR.one (ratR.add ratR.one x.w) := of_cert ratR ratO _ _ _ w0 (by lib_ring)
  have dp := BallMass.pos_up _ _ LimLe.one_pos p1
  have hj : ratR.mul (invQ (ratR.add ratR.one x.w)) (ratR.add ratR.one x.w) = ratR.one := (ratR.mul_comm _ _).trans (LibRat.mul_invQ _ dp.2)
  have j0 := (SphPos.inv_pos _ dp).1
  have j1 : ratO.le (invQ (ratR.add ratR.one x.w)) ratR.one := by
    refine ratO.le_trans _ _ _ ?_ (R2aAbs.leq ratR ratO _ _ hj)
    exact of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ j0 w0) (by lib_ring)
  refine ⟨dp.1, _, hj, ?_⟩
  generalize invQ (ratR.add ratR.one x.w) = j at j0 j1
  clear hj dp p1
  have hu := to_sub ratR ratO _ _ (R2aAbs.leq ratR ratO _ _ ux)
  obtain ⟨w, ⟨a, b, c⟩⟩ := x
  have sw := SphPos.sq0 (ratR.add ratR.one (ratR.neg w))
  refine ⟨co1 j a η η0 j0 j1 ?_, co1 j b η η0 j0 j1 ?_, co1 j c η η0 j0 j1 ?_⟩
  · exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ hs hu) (nn_add ratR ratO _ _ sw (nn_add ratR ratO _ _ (SphPos.sq0 b) (SphPos.sq0 c)))) (by
      dsimp only [qn, nr, dot]
      lib_ring)
  · exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ hs hu) (nn_add ratR ratO _ _ sw (nn_add ratR ratO _ _ (SphPos.sq0 a) (SphPos.sq0 c)))) (by
      dsimp only [qn, nr, dot]
      lib_ring)
  · exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ hs hu) (nn_add ratR ratO _ _ sw (nn_add ratR ratO _ _ (SphPos.sq0 a) (SphPos.sq0 b)))) (by
      dsimp only [qn, nr, dot]
      lib_ring)

theorem al_of (η : Q) (η0 : ratO.le ratR.zero η) (η1 : ratO.le η ratR.one) : ∀ (n : Nat) (y : Cf ratR n),
    (∀ k, k < n → ratO.le (SheetSum.df ratR (vl ratR n y k)) (ratR.mul η η)) → Al η n y
  | 0, _, _ => trivial
  | n + 1, y, h => ⟨sm_of y.1.1 y.1.2 η η0 η1 (h 0 (Nat.succ_pos n)), al_of η η0 η1 n y.2 (fun k hk => h (k + 1) (Nat.succ_lt_succ hk))⟩

/-! ## the weight -/

section
variable (n : Nat) (P : List (Nat × Nat × Nat × Nat)) (ρ : Q) (ρ0 : ratO.le ratR.zero ρ) (hρ : ratO.le (ratR.mul ρ (ratR.add (cN ratR P.length) (cN ratR P.length))) ratR.one)
  (M M' : Nat) (e2 ε : Q) (hε : ratO.le (ratR.mul (cN ratR M') (PolyCut.pw ratR (ratR.add ratR.one (ratR.neg (ratR.mul ρ e2))) M)) ε)

include ρ0 hρ hε in
/-- **the polynomial weight is small at large energy** -/
theorem gq_sm (z : Cf ratR n) (h : ratO.le e2 (SliceCut.df n P z)) : ratO.le (PolySg.gq n P ρ M M' z) ε := by
  have u0 := PolySg.uq_nn n P ρ ρ0 hρ z
  have u1 := PolySg.uq_le1 n P ρ ρ0 z
  have a : ratO.le (PolySg.uq n P ρ z) (ratR.add ratR.one (ratR.neg (ratR.mul ρ e2))) := by
    refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ ρ0 (to_sub ratR ratO _ _ h)) ?_
    unfold PolySg.uq
    generalize SliceCut.df n P z = e
    lib_ring
  exact ratO.le_trans _ _ _ (PolyCut.q_up ratR ratO one_nn _ u0 u1 M M')
    (ratO.le_trans _ _ _ (ExpProdTail.mul_le_l ratR ratO _ (SU2CharExp.cN_nn ratR ratO one_nn M') (PolyCut.pw_mo ratR ratO one_nn _ _ u0 a M)) hε)
end

/-! ## the fibre -/

section
variable (q m : Nat) (hV : (cu (q + 1)).1 * (cu (q + 1)).2.1 * (cu (q + 1)).2.2 = m + 1) (b s : Q) (b0 : ratO.le ratR.zero b) (bn : b ≠ ratR.zero) (s0 : ratO.le ratR.zero s) (d : Nat)
  (hs : ratO.le (ratR.add (cN ratR (d + 1)) (cN ratR (d + 1))) (ratR.mul b s))
  (c : Nat) (η : Q) (η0 : ratO.le ratR.zero η) (η1 : ratO.le η ratR.one) (hη : ratO.le (ratR.mul (cN ratR (FibNear.Nn q c * FibNear.Nn q c)) s) (ratR.mul η η))
  (ρ : Q) (ρ0 : ratO.le ratR.zero ρ) (hρ : ratO.le (ratR.mul ρ (ratR.add (cN ratR (Pb (cu (q + 1)) m).length) (cN ratR (Pb (cu (q + 1)) m).length))) ratR.one)
  (M M' : Nat) (e2 ε : Q) (he : ratO.le (ratR.mul b e2) (cN ratR (d + 1)))
  (hε : ratO.le (ratR.mul (cN ratR M') (PolyCut.pw ratR (ratR.add ratR.one (ratR.neg (ratR.mul ρ e2))) M)) ε)

include hV b0 bn s0 hs η0 η1 hη ρ0 hρ he hε in
/-- **the cut-off of the plaquettes is a cut-off around one point of the fibre** -/
theorem gs (x : Cf ratR 3) (hc : ∀ μ, μ < 3 → TorusComb.Fu ratR ratO (vl ratR 3 x μ) c s) (y : Cf ratR (m + m)) :
    Al η (m + m) y ∨ ratO.le (PolySg.gq (m + m + 3 + m) (Pb (cu (q + 1)) m) ρ M M' (SliceCut.pt3 (m + m) 3 m x y)) ε := by
  cases hx : SliceCut.big (m + m + 3 + m) b (Pb (cu (q + 1)) m) d (SliceCut.pt3 (m + m) 3 m x y) with
  | false => exact Or.inl (al_of η η0 η1 (m + m) y (fun k hk => ratO.le_trans _ _ _ (FibNear.fib q m hV b s b0 bn s0 d hs x y hx c hc k hk) hη))
  | true =>
    have t := of_cert ratR ratO (cN ratR (d + 1)) (ratR.mul b (SliceCut.df (m + m + 3 + m) (Pb (cu (q + 1)) m) (SliceCut.pt3 (m + m) 3 m x y))) _ (TrunStep.of_nn _ (LibIVTRoot.sgnQ_t _ hx)) rfl
    have t2 := ratO.le_trans _ _ _ he t
    rw [ratR.mul_comm b e2, ratR.mul_comm b (SliceCut.df _ _ _)] at t2
    exact Or.inr (gq_sm (m + m + 3 + m) (Pb (cu (q + 1)) m) ρ ρ0 hρ M M' e2 ε hε _ (ratO.pos_cancel _ _ b b0 bn t2))
end

/-! ## the numbers -/

theorem pwe (x : Q) : ∀ n, PolyCut.pw ratR x n = LinkIntegral.pwR ratR x n
  | 0 => rfl
  | n + 1 => by
    show ratR.mul x (PolyCut.pw ratR x n) = ratR.mul (LinkIntegral.pwR ratR x n) x
    rw [pwe x n, ratR.mul_comm]

theorem harch (δ C : Q) (d0 : ratO.le ratR.zero δ) (dn : δ ≠ ratR.zero) : ∃ n : Nat, ¬ ratO.le (ratR.mul (cN ratR n) δ) C := by
  obtain ⟨n, _, hn⟩ := GridAll.ar (ratR.add C ratR.one) δ ⟨d0, dn⟩
  refine ⟨n, fun h => ?_⟩
  have a := to_sub ratR ratO _ _ (ratO.le_trans _ _ _ hn h)
  have z : ratO.le ratR.one ratR.zero := of_cert ratR ratO _ _ _ a (by lib_ring)
  exact LimLe.one_pos.2 (ratO.le_antisymm _ _ z LimLe.one_pos.1)

theorem pws (θ ε : Q) (h : ratO.le ratR.zero θ) (hd : Pos ratR ratO (ratR.add ratR.one (ratR.neg θ))) (hε : Pos ratR ratO ε) : ∃ n, ratO.le (PolyCut.pw ratR θ n) ε := by
  obtain ⟨n, hn⟩ := MKDecFlow.pw_small ratR ratO one_nn harch θ ε h hd hε
  exact ⟨n, by rw [pwe]; exact hn⟩

theorem cp (n : Nat) : Pos ratR ratO (cN ratR (n + 1)) :=
  BallMass.pos_up _ _ LimLe.one_pos (of_cert ratR ratO _ _ _ (SU2CharExp.cN_nn ratR ratO one_nn n) (by
    show ratR.add (ratR.add ratR.one (cN ratR n)) (ratR.neg ratR.one) = _
    lib_ring))

/-- **the degrees of the weight exist** -/
theorem num (ρ e2 ε δ θ : Q) (ρp : Pos ratR ratO ρ) (ep : Pos ratR ratO e2) (h : ratO.le (ratR.mul ρ e2) ratR.one) (εp : Pos ratR ratO ε) (δp : Pos ratR ratO δ)
    (θp : Pos ratR ratO θ) (θ1 : Pos ratR ratO (ratR.add ratR.one (ratR.neg θ))) :
    ∃ (M M' : Nat) (e1 : Q), Pos ratR ratO e1 ∧ ratO.le (ratR.mul (cN ratR M) (ratR.mul ρ e1)) θ ∧ ratO.le (PolyCut.pw ratR θ M') δ ∧
      ratO.le (ratR.mul (cN ratR M') (PolyCut.pw ratR (ratR.add ratR.one (ratR.neg (ratR.mul ρ e2))) M)) ε := by
  obtain ⟨M', h1⟩ := pws θ δ θp.1 θ1 δp
  have re := B2Box.pos_mul ratR ratO _ _ ρp ep
  have e : ratR.add ratR.one (ratR.neg (ratR.add ratR.one (ratR.neg (ratR.mul ρ e2)))) = ratR.mul ρ e2 := by lib_ring
  have i1 := SphPos.inv_pos _ (cp M')
  obtain ⟨M, h2⟩ := pws (ratR.add ratR.one (ratR.neg (ratR.mul ρ e2))) (ratR.mul ε (invQ (cN ratR (M' + 1)))) (to_sub ratR ratO _ _ h) (by rw [e]; exact re) (B2Box.pos_mul ratR ratO _ _ εp i1)
  have cr := B2Box.pos_mul ratR ratO _ _ (cp M) ρp
  have i2 := SphPos.inv_pos _ cr
  refine ⟨M, M', ratR.mul θ (invQ (ratR.mul (cN ratR (M + 1)) ρ)), B2Box.pos_mul ratR ratO _ _ θp i2, ?_, h1, ?_⟩
  · have k := LibRat.mul_invQ _ cr.2
    have a := ratO.mul_nonneg _ _ ρp.1 (ratO.mul_nonneg _ _ θp.1 i2.1)
    generalize invQ (ratR.mul (cN ratR (M + 1)) ρ) = j at k a
    have k' : ratR.mul θ (ratR.mul (ratR.mul (ratR.add ratR.one (cN ratR M)) ρ) j) = ratR.mul θ ratR.one := congrArg (ratR.mul θ) k
    refine ratO.le_trans _ _ _ ?_ (R2aAbs.leq ratR ratO _ _ (k'.trans (by lib_ring)))
    exact of_cert ratR ratO _ _ _ a (by lib_ring)
  · have k := LibRat.mul_invQ _ (cp M').2
    have p0 := PolyCut.pw_nn ratR ratO one_nn _ (to_sub ratR ratO _ _ h) M
    have a := ExpProdTail.mul_le_l ratR ratO _ (cp M').1 h2
    generalize PolyCut.pw ratR (ratR.add ratR.one (ratR.neg (ratR.mul ρ e2))) M = p at p0 a
    generalize invQ (cN ratR (M' + 1)) = j at k a
    have k' : ratR.mul ε (ratR.mul (cN ratR (M' + 1)) j) = ratR.mul ε ratR.one := congrArg (ratR.mul ε) k
    refine ratO.le_trans _ _ _ ?_ (ratO.le_trans _ _ _ a (R2aAbs.leq ratR ratO _ _ (Eq.trans ?_ (k'.trans (by lib_ring)))))
    · refine of_cert ratR ratO _ _ _ p0 ?_
      show ratR.add (ratR.mul (ratR.add ratR.one (cN ratR M')) p) (ratR.neg (ratR.mul (cN ratR M') p)) = p
      lib_ring
    · generalize cN ratR (M' + 1) = z
      lib_ring

end FibCut
#print axioms FibCut.co1
#print axioms FibCut.sm_of
#print axioms FibCut.al_of
#print axioms FibCut.gq_sm
#print axioms FibCut.gs
#print axioms FibCut.pwe
#print axioms FibCut.harch
#print axioms FibCut.pws
#print axioms FibCut.cp
#print axioms FibCut.num
