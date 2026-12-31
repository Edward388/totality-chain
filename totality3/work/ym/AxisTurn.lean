/-
  ym/AxisTurn — T45, CL1-b3 (Band0, region of BandP, step 47m-15ck): a rational rotation which brings the axis of a unit quaternion near the third axis.
    au          a ↦ i U a U*, for a quaternion U with i |U|² = 1; U need not be a unit quaternion
    au_mul au_qc au_n au_cm    it is an automorphism, and keeps the length and the size of commutators
    au_x au_y   for U = (0, x, y, z + s) and a = (w, x, y, z) the first two numbers of the image are i E x and i E y, E = x² + y² + z² − s²
    turn        **for every h > 0 there are such U and i with |image off the third axis|² ≤ h², and the third number of U is not 0**
  s is a rational number near ± the length of (x, y, z), and the sign is that of z; the rotation is the half turn about the bisector.  A function of plaquette traces does not
  change under au, applied to all links, so no invariance of a sum is needed for it.  The use for the cells of the box is not carried out here; BandP, Band0 and T45 stay open.
  Lean 4 core only, no axioms.
-/
import ym.AxisNear
import ym.FormBase
import ym.SphPos

namespace AxisTurn

open YMChain QBinom UVRec TwistGap SheetSum PathShift
open RectStokes hiding qs
open FormBase (qs)
open AxisNear (ps cm)

section
variable {R : Type} (K : DetChain.CRing R)

theorem qs_mr (c : R) (p q : H4 R) : qm K p (qs K c q) = qs K c (qm K p q) := by
  cases p with | mk a0 v =>
  cases v
  cases q with | mk b0 u =>
  cases u
  apply h4_ext <;> (dsimp only [qs, qm, dot, cr, TwistGap.sc, ad, ng]; lib_ring)

theorem qs_ml (c : R) (p q : H4 R) : qm K (qs K c p) q = qs K c (qm K p q) := by
  cases p with | mk a0 v =>
  cases v
  cases q with | mk b0 u =>
  cases u
  apply h4_ext <;> (dsimp only [qs, qm, dot, cr, TwistGap.sc, ad, ng]; lib_ring)

theorem qs_qs (c d : R) (q : H4 R) : qs K c (qs K d q) = qs K (K.mul c d) q := by
  cases q with | mk b0 u =>
  cases u
  apply h4_ext <;> (dsimp only [qs]; lib_ring)

theorem qs_1 (q : H4 R) : qs K K.one q = q := by
  cases q with | mk b0 u =>
  cases u
  apply h4_ext <;> (dsimp only [qs]; lib_ring)

theorem qn_qs (c : R) (q : H4 R) : qn K (qs K c q) = K.mul (K.mul c c) (qn K q) := by
  cases q with | mk b0 u =>
  cases u
  dsimp only [qs, qn, nr, dot]
  lib_ring

theorem mid (U q : H4 R) : qm K (qc K U) (qm K U q) = qs K (qn K U) q := by
  cases U with | mk a0 v =>
  cases v
  cases q with | mk b0 u =>
  cases u
  apply h4_ext <;> (dsimp only [qs, qm, qc, qn, nr, dot, cr, TwistGap.sc, ad, ng]; lib_ring)

/-- **the automorphism** -/
def au (U : H4 R) (i : R) (a : H4 R) : H4 R := qs K i (qm K U (qm K a (qc K U)))

variable (U : H4 R) (i : R) (hi : K.mul i (qn K U) = K.one)

include hi in
theorem au_mul (a b : H4 R) : qm K (au K U i a) (au K U i b) = au K U i (qm K a b) := by
  unfold au
  rw [qs_ml, qs_mr, qm_assoc K U, qm_assoc K a, mid, qs_mr, qs_mr, qs_qs, qs_qs, qm_assoc K a b, show K.mul (K.mul i i) (qn K U) = i from Eq.trans (b := K.mul i (K.mul i (qn K U))) (by lib_ring) (by rw [hi]; lib_ring)]

theorem au_qc (a : H4 R) : qc K (au K U i a) = au K U i (qc K a) := by
  unfold au
  rw [FormBase.qc_qs, qc_qm, qc_qm, TorusComb.qcc, qm_assoc]

include hi in
theorem au_n (a : H4 R) : qn K (au K U i a) = qn K a := by
  unfold au
  rw [qn_qs, qn_mul, qn_mul, qn_qc]
  refine Eq.trans (b := K.mul (K.mul (K.mul i (qn K U)) (K.mul i (qn K U))) (qn K a)) (by lib_ring) ?_
  rw [hi]
  lib_ring

include hi in
theorem au_1 : au K U i (qo K) = qo K := by
  unfold au
  rw [one_qm]
  have e : qm K U (qc K U) = qs K (qn K U) (qo K) := by
    cases U with | mk a0 v =>
    cases v
    apply h4_ext <;> (dsimp only [qs, qo, qm, qc, qn, nr, dot, cr, TwistGap.sc, ad, ng]; lib_ring)
  rw [e, qs_qs, hi, qs_1]

theorem au_di (a b : H4 R) : GaugeNear.di K (au K U i a) (au K U i b) = au K U i (GaugeNear.di K a b) := by
  cases U with | mk a0 v =>
  cases v
  cases a with | mk b0 u =>
  cases u
  cases b with | mk c0 t =>
  cases t
  apply h4_ext <;> (dsimp only [au, GaugeNear.di, qa, qg, qs, qm, qc, dot, cr, TwistGap.sc, ad, ng]; lib_ring)

include hi in
theorem au_df (a : H4 R) : df K (au K U i a) = df K a := by
  rw [AxisNear.df_1, AxisNear.df_1]
  have e := au_di K U i a (qo K)
  rw [au_1 K U i hi] at e
  rw [e, au_n K U i hi]

include hi in
/-- the size of the commutator -/
theorem au_cm (a b : H4 R) : cm K (au K U i a) (au K U i b) = cm K a b := by
  unfold cm
  rw [au_mul K U i hi, au_mul K U i hi, au_qc, au_mul K U i hi, au_df K U i hi]

theorem au_x (w x y z s : R) : (au K ⟨K.zero, ⟨x, y, K.add z s⟩⟩ i ⟨w, ⟨x, y, z⟩⟩).v.x = K.mul (K.mul i (K.add (K.add (K.add (K.mul x x) (K.mul y y)) (K.mul z z)) (K.neg (K.mul s s)))) x := by
  dsimp only [au, qs, qm, qc, dot, cr, TwistGap.sc, ad, ng]
  lib_ring

theorem au_y (w x y z s : R) : (au K ⟨K.zero, ⟨x, y, K.add z s⟩⟩ i ⟨w, ⟨x, y, z⟩⟩).v.y = K.mul (K.mul i (K.add (K.add (K.add (K.mul x x) (K.mul y y)) (K.mul z z)) (K.neg (K.mul s s)))) y := by
  dsimp only [au, qs, qm, qc, dot, cr, TwistGap.sc, ad, ng]
  lib_ring

end

open LibRat Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing

theorem turn0 (w x y z s r h E D i : Q) (hE : E = ratR.add (ratR.add (ratR.add (ratR.mul x x) (ratR.mul y y)) (ratR.mul z z)) (ratR.neg (ratR.mul s s))) (hD : D = qn ratR (⟨ratR.zero, ⟨x, y, ratR.add z s⟩⟩ : H4 Q))
    (hs : ratR.mul s s = ratR.mul r r) (sz : ratO.le ratR.zero (ratR.mul s z)) (E0 : ratO.le ratR.zero E) (hEr : ratO.le E (ratR.mul h r)) (h0 : ratO.le ratR.zero h) (r0 : ratO.le ratR.zero r) (i0 : ratO.le ratR.zero i) (hi : ratR.mul i D = ratR.one) :
    ratO.le (ps ratR (au ratR ⟨ratR.zero, ⟨x, y, ratR.add z s⟩⟩ i ⟨w, ⟨x, y, z⟩⟩)) (ratR.mul h h) := by
  unfold ps
  rw [au_x, au_y, ← hE]
  have sq := TwistGap.sq0 ratR ratO
  -- x² + y² ≤ D and r² ≤ D
  have d1 : ratO.le (ratR.add (ratR.mul x x) (ratR.mul y y)) D := by
    refine of_cert ratR ratO _ _ _ (sq (ratR.add z s)) ?_
    rw [hD]
    dsimp only [qn, nr, dot]
    lib_ring
  have d2 : ratO.le (ratR.mul r r) D := by
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (sq x) (sq y)) (nn_add ratR ratO _ _ (sq z) (nn_add ratR ratO _ _ sz sz))) ?_
    rw [hD, ← hs]
    dsimp only [qn, nr, dot]
    lib_ring
  have e2 : ratO.le (ratR.mul E E) (ratR.mul (ratR.mul h r) (ratR.mul h r)) := by
    have a := ratO.mul_nonneg _ _ E0 (to_sub ratR ratO _ _ hEr)
    have b := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ h0 r0) (to_sub ratR ratO _ _ hEr)
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ a b) ?_
    lib_ring
  -- i² E² (x² + y²) ≤ i² E² D = i E² ≤ i h² r² ≤ h²
  have iE := ratO.mul_nonneg _ _ (sq i) (sq E)
  have a1 := ratO.mul_nonneg _ _ iE (to_sub ratR ratO _ _ d1)
  have a2 := ratO.mul_nonneg _ _ i0 (to_sub ratR ratO _ _ e2)
  have a3 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ i0 (sq h)) (to_sub ratR ratO _ _ d2)
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ a1 (nn_add ratR ratO _ _ a2 a3)) ?_
  have k1 : ratR.mul (ratR.mul (ratR.mul i i) (ratR.mul E E)) D = ratR.mul i (ratR.mul E E) := by
    refine Eq.trans (b := ratR.mul (ratR.mul i D) (ratR.mul i (ratR.mul E E))) (by lib_ring) ?_
    rw [hi, ratR.one_mul]
  have k2 : ratR.mul (ratR.mul i (ratR.mul h h)) D = ratR.mul h h := by
    refine Eq.trans (b := ratR.mul (ratR.mul i D) (ratR.mul h h)) (by lib_ring) ?_
    rw [hi, ratR.one_mul]
  refine Eq.trans (b := ratR.add (ratR.add (ratR.mul (ratR.mul (ratR.mul i i) (ratR.mul E E)) D) (ratR.neg (ratR.mul (ratR.mul (ratR.mul i i) (ratR.mul E E)) (ratR.add (ratR.mul x x) (ratR.mul y y)))))
    (ratR.add (ratR.neg (ratR.mul i (ratR.mul E E))) (ratR.mul (ratR.mul i (ratR.mul h h)) D))) ?_ (by lib_ring)
  rw [k1, k2]
  lib_ring

/-- **the axis is brought near the third axis** -/
theorem turn (a : H4 Q) (n0 : Pos ratR ratO (nr ratR a.v)) (h : Q) (hh : Pos ratR ratO h) :
    ∃ (U : H4 Q) (i : Q), ratR.mul i (qn ratR U) = ratR.one ∧ U.w = ratR.zero ∧ U.v.z ≠ ratR.zero ∧ ratO.le (ps ratR (au ratR U i a)) (ratR.mul h h) := by
  obtain ⟨r, hr, r1, r2⟩ := SphPos.sqrt_near _ h n0 hh
  cases a with | mk w v =>
  cases v with | mk x y z =>
  have key : ∀ s, ratR.mul s s = ratR.mul r r → ratO.le ratR.zero (ratR.mul s z) → ∃ (U : H4 Q) (i : Q), ratR.mul i (qn ratR U) = ratR.one ∧ U.w = ratR.zero ∧ U.v.z ≠ ratR.zero ∧
      ratO.le (ps ratR (au ratR U i ⟨w, ⟨x, y, z⟩⟩)) (ratR.mul h h) := fun s hs sz => by
    have sq := TwistGap.sq0 ratR ratO
    have rr := HomPos.pos_mul _ _ hr hr
    have ne : ratR.add z s ≠ ratR.zero := fun e => rr.2 (by
      have q : ratR.add (ratR.mul z z) (ratR.add (ratR.add (ratR.mul s z) (ratR.mul s z)) (ratR.mul s s)) = ratR.zero := by
        refine Eq.trans (b := ratR.mul (ratR.add z s) (ratR.add z s)) (by lib_ring) ?_
        rw [e]
        lib_ring
      refine ratO.le_antisymm _ _ ?_ rr.1
      rw [← q, ← hs]
      refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (sq z) (nn_add ratR ratO _ _ sz sz)) ?_
      lib_ring)
    have pD : Pos ratR ratO (qn ratR (⟨ratR.zero, ⟨x, y, ratR.add z s⟩⟩ : H4 Q)) := by
      have l : ratO.le (ratR.mul r r) (qn ratR (⟨ratR.zero, ⟨x, y, ratR.add z s⟩⟩ : H4 Q)) := by
        refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (sq x) (sq y)) (nn_add ratR ratO _ _ (sq z) (nn_add ratR ratO _ _ sz sz))) ?_
        rw [← hs]
        dsimp only [qn, nr, dot]
        lib_ring
      exact ⟨ratO.le_trans _ _ _ rr.1 l, fun e => rr.2 (by
        rw [e] at l
        exact ratO.le_antisymm _ _ l rr.1)⟩
    have hi := (ratR.mul_comm _ _).trans (mul_invQ _ pD.2)
    refine ⟨_, invQ (qn ratR (⟨ratR.zero, ⟨x, y, ratR.add z s⟩⟩ : H4 Q)), hi, rfl, ne, ?_⟩
    have e : ratR.add (nr ratR (⟨x, y, z⟩ : V3 Q)) (ratR.neg (ratR.mul r r)) = ratR.add (ratR.add (ratR.add (ratR.mul x x) (ratR.mul y y)) (ratR.mul z z)) (ratR.neg (ratR.mul s s)) := by
      rw [hs]
      dsimp only [nr, dot]
    refine turn0 w x y z s r h _ _ _ rfl rfl hs sz ?_ ?_ hh.1 hr.1 (SphPos.inv_pos _ pD).1 hi
    · rw [← e]
      exact to_sub ratR ratO _ _ r1
    · rw [← e]
      exact r2
  cases ratO.le_total ratR.zero z with
  | inl q => exact key r rfl (ratO.mul_nonneg _ _ hr.1 q)
  | inr q =>
    refine key (ratR.neg r) (by lib_ring) (of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ hr.1 (to_sub ratR ratO _ _ q)) ?_)
    lib_ring

end AxisTurn
#print axioms AxisTurn.qs_mr
#print axioms AxisTurn.qs_ml
#print axioms AxisTurn.qs_qs
#print axioms AxisTurn.qs_1
#print axioms AxisTurn.qn_qs
#print axioms AxisTurn.mid
#print axioms AxisTurn.au_mul
#print axioms AxisTurn.au_qc
#print axioms AxisTurn.au_n
#print axioms AxisTurn.au_1
#print axioms AxisTurn.au_di
#print axioms AxisTurn.au_df
#print axioms AxisTurn.au_cm
#print axioms AxisTurn.au_x
#print axioms AxisTurn.au_y
#print axioms AxisTurn.turn0
#print axioms AxisTurn.turn
