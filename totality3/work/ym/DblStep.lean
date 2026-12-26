/-
  ym/DblStep — T45, CL1-b3, step 4b, route 3: the algebra of doubling the time side for two flux sectors.
  Numbers h, T, m, D stand for the sector X at the times t/2, t, 3t/2, 2t and Y, Y' for the sector Y at the times t, 2t.
    cube       T² ≤ h m and m² ≤ T D ⇒ T³ ≤ h² D
    dbl_step   **Y h² ≤ 2θ T² ⇒ Y' T² ≤ 2θ² D²**, if 2Y' ≤ Y² and T³ ≤ h² D: the quantity Y_t X_(t/2)² / (2 X_t²) is at least squared
    entry_rat  Y h² ≤ 2θ T² and 2T ≤ h² ⇒ Y ≤ θ T
    rat_of     Y ≤ θ T ⇒ (1 − θ)(T + Y) ≤ (1 + θ)(T − Y)
  The quantity Y_t X_(t/2)² / X_t² contains no constant that depends on the volume.  Lean 4 core only, no axioms.
-/
import ym.SliceFlux

namespace DblStep

open LibRat LibRing Open.YangMillsC.RatORing

theorem nn_add (a b : Q) (ha : ratO.le ratR.zero a) (hb : ratO.le ratR.zero b) : ratO.le ratR.zero (ratR.add a b) := by
  have q := ratO.add_le_add _ _ _ _ ha hb
  rw [ratR.zero_add] at q
  exact q

theorem pos_dbl (a : Q) (h : YMChain.Pos ratR ratO a) : YMChain.Pos ratR ratO (ratR.add a a) := by
  have q := HomPos.pos_mul _ _ SliceFlux.two_pos h
  rw [show ratR.mul (ratR.add ratR.one ratR.one) a = ratR.add a a by lib_ring] at q
  exact q

theorem of_id (c x y z : Q) (hc : YMChain.Pos ratR ratO c) (e : ratR.mul c (ratR.add y (ratR.neg x)) = z) (hz : ratO.le ratR.zero z) : ratO.le x y := by
  apply UVRec.of_sub ratR ratO
  rw [← e] at hz
  exact B2Box.nn_cancel ratR ratO _ _ hc hz

theorem cube (h T m D : Q) (h0 : ratO.le ratR.zero h) (T0 : YMChain.Pos ratR ratO T) (m0 : ratO.le ratR.zero m)
    (h1 : ratO.le (ratR.mul T T) (ratR.mul h m)) (h2 : ratO.le (ratR.mul m m) (ratR.mul T D)) : ratO.le (ratR.mul T (ratR.mul T T)) (ratR.mul (ratR.mul h h) D) := by
  have a1 := UVRec.to_sub ratR ratO _ _ h1
  have a2 := UVRec.to_sub ratR ratO _ _ h2
  refine of_id T _ _ (ratR.add (ratR.mul (ratR.mul h h) (ratR.add (ratR.mul T D) (ratR.neg (ratR.mul m m))))
    (ratR.mul (ratR.add (ratR.mul h m) (ratR.neg (ratR.mul T T))) (ratR.add (ratR.mul h m) (ratR.mul T T)))) T0 (by lib_ring) ?_
  exact nn_add _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ h0 h0) a2)
    (ratO.mul_nonneg _ _ a1 (nn_add _ _ (ratO.mul_nonneg _ _ h0 m0) (ratO.mul_nonneg _ _ T0.1 T0.1)))

/-- **one doubling** -/
theorem dbl_step (h T D Y Y' θ : Q) (h0 : YMChain.Pos ratR ratO h) (T0 : ratO.le ratR.zero T) (D0 : ratO.le ratR.zero D) (Y0 : ratO.le ratR.zero Y)
    (θ0 : ratO.le ratR.zero θ) (hd : ratO.le (ratR.add Y' Y') (ratR.mul Y Y)) (hc : ratO.le (ratR.mul T (ratR.mul T T)) (ratR.mul (ratR.mul h h) D))
    (hq : ratO.le (ratR.mul Y (ratR.mul h h)) (ratR.mul (ratR.add θ θ) (ratR.mul T T))) :
    ratO.le (ratR.mul Y' (ratR.mul T T)) (ratR.mul (ratR.add (ratR.mul θ θ) (ratR.mul θ θ)) (ratR.mul D D)) := by
  have a1 := UVRec.to_sub ratR ratO _ _ hd
  have a2 := UVRec.to_sub ratR ratO _ _ hc
  have a3 := UVRec.to_sub ratR ratO _ _ hq
  have hh := HomPos.pos_mul _ _ h0 h0
  have t2 := ratO.mul_nonneg _ _ T0 T0
  have t3 := ratO.mul_nonneg _ _ T0 t2
  have tt := nn_add _ _ θ0 θ0
  have two : YMChain.Pos ratR ratO (ratR.add (ratR.mul (ratR.mul h h) (ratR.mul h h)) (ratR.mul (ratR.mul h h) (ratR.mul h h))) :=
    pos_dbl _ (HomPos.pos_mul _ _ hh hh)
  refine of_id _ _ _ (ratR.add (ratR.mul (ratR.mul (ratR.mul (ratR.mul h h) (ratR.mul h h)) (ratR.mul T T)) (ratR.add (ratR.mul Y Y) (ratR.neg (ratR.add Y' Y'))))
    (ratR.add (ratR.mul (ratR.mul (ratR.add θ θ) (ratR.add θ θ)) (ratR.mul (ratR.add (ratR.mul (ratR.mul h h) D) (ratR.neg (ratR.mul T (ratR.mul T T)))) (ratR.add (ratR.mul (ratR.mul h h) D) (ratR.mul T (ratR.mul T T)))))
      (ratR.mul (ratR.mul T T) (ratR.mul (ratR.add (ratR.mul (ratR.add θ θ) (ratR.mul T T)) (ratR.neg (ratR.mul Y (ratR.mul h h)))) (ratR.add (ratR.mul (ratR.add θ θ) (ratR.mul T T)) (ratR.mul Y (ratR.mul h h))))))) two (by lib_ring) ?_
  refine nn_add _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ hh.1 hh.1) t2) a1) (nn_add _ _ ?_ ?_)
  · exact ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ tt tt) (ratO.mul_nonneg _ _ a2 (nn_add _ _ (ratO.mul_nonneg _ _ hh.1 D0) t3))
  · exact ratO.mul_nonneg _ _ t2 (ratO.mul_nonneg _ _ a3 (nn_add _ _ (ratO.mul_nonneg _ _ tt t2) (ratO.mul_nonneg _ _ Y0 hh.1)))

theorem entry_rat (h T Y θ : Q) (T0 : YMChain.Pos ratR ratO T) (Y0 : ratO.le ratR.zero Y) (h1 : ratO.le (ratR.add T T) (ratR.mul h h))
    (hq : ratO.le (ratR.mul Y (ratR.mul h h)) (ratR.mul (ratR.add θ θ) (ratR.mul T T))) : ratO.le Y (ratR.mul θ T) := by
  have a1 := UVRec.to_sub ratR ratO _ _ h1
  have a3 := UVRec.to_sub ratR ratO _ _ hq
  exact of_id (ratR.add T T) _ _ (ratR.add (ratR.mul Y (ratR.add (ratR.mul h h) (ratR.neg (ratR.add T T)))) (ratR.add (ratR.mul (ratR.add θ θ) (ratR.mul T T)) (ratR.neg (ratR.mul Y (ratR.mul h h)))))
    (pos_dbl _ T0) (by lib_ring) (nn_add _ _ (ratO.mul_nonneg _ _ Y0 a1) a3)

theorem rat_of (T Y θ : Q) (h : ratO.le Y (ratR.mul θ T)) :
    ratO.le (ratR.mul (ratR.add ratR.one (ratR.neg θ)) (ratR.add T Y)) (ratR.mul (ratR.add ratR.one θ) (ratR.add T (ratR.neg Y))) := by
  have a := UVRec.to_sub ratR ratO _ _ h
  apply UVRec.of_sub ratR ratO
  refine ratO.le_trans _ _ _ (nn_add _ _ a a) (R2aAbs.leq ratR ratO _ _ ?_)
  lib_ring

end DblStep

#print axioms DblStep.cube
#print axioms DblStep.dbl_step
#print axioms DblStep.entry_rat
#print axioms DblStep.rat_of
