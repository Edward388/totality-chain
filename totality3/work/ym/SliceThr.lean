/-
  ym/SliceThr — T45, CL1-b3 (Band0, region of BandP, step 47m-10f): the kernel of a time slice in three parts, and its loss from the comparison on cells.
  K_n is the kernel of n + 1 steps of a symmetric polynomial kernel V; the integral over the S links is a finite sum with weights W which is exact to a large degree.
    val      a composition is a finite sum over the points between
    thr      **K_(a + (m + a + 1) + 1)(x,y) = Σ_z Σ_z' K_a(x,z) (W(z) K_m(z,z') W(z')) K_a(y,z')**, the form of ym/FibOne.mk3
    loss     **so ym/FibCel.Cmp for K_a, on a division of the points into N cells, gives ((1 - k B) t)² ≤ c⁴ N Σ Σ K²** for the kernel of the slice over all
             a + (m + a + 1) + 2 steps
  Hypotheses: K_a ≥ 0 and K_m ≥ 0 at the points, and Cmp, which is OPEN for the slice of a box.  A fixed truncation of the action.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.FibCel

namespace SliceThr

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP HaarGenI SlabInt SliceKer SliceTri
open SU2Char (cN)
open GaussSum (sm)
open HaarSum (enc enc_len enc_uc)
open SliceGp (Un)
open LinkInv (wn ln wn_nn)
open CubeMono (I)
open ChiExp (Exa)
open FibOne (mk3)
open BoxModes (li)

/-- a point of the finite sum as a configuration of the slice -/
def pt (S : Nat) (z : SliceGp.Cf ratR S) : Pt S := ⟨enc S z, enc_len S z, enc_uc S z⟩

/-- **a composition as a finite sum** -/
theorem val (S : Nat) (A B : MP) : ∃ D0, ∀ D (w : Un ratR → Q) (l : List (Un ratR)), D0 ≤ D → Exa w l D → ∀ x y : Pt S,
    Kr S (cmp S A B) x y = sm ratR (fun z => ratR.mul (wn w S z) (ratR.mul (Kr S A x (pt S z)) (Kr S B (pt S z) y))) (ln l S) := by
  obtain ⟨D0, h⟩ := KerSum.dg_ex (mpMul (pk S 3 1 0 A) (pk S 3 0 2 B))
  refine ⟨D0, fun D w l hD hx x y => ?_⟩
  refine (KerSum.iL_sum w l D hx (cat [x.1, y.1]) S _ (PolyMap.dg_le D0 D hD _ h)).trans ?_
  refine CellLoss.sm_cg ratR _ _ (fun z => congrArg (ratR.mul (wn w S z)) ?_) (ln l S)
  exact cmp_in S A B (enc S z) x.1 y.1 (enc_len S z) x.2.1 y.2.1

/-- the middle part with the weights -/
def Md (S : Nat) (w : Un ratR → Q) (M : MP) (z z' : SliceGp.Cf ratR S) : Q := ratR.mul (ratR.mul (wn w S z) (Kr S M (pt S z) (pt S z'))) (wn w S z')

/-- **the kernel in three parts** -/
theorem thr (S : Nat) (V : MP) (hV : Sy S V) (a m : Nat) : ∃ D0, ∀ D (w : Un ratR → Q) (l : List (Un ratR)), D0 ≤ D → Exa w l D → ∀ x y : Pt S,
    Kr S (kp S V (a + (m + a + 1) + 1)) x y =
      mk3 ratR (ln l S) (Md S w (kp S V m)) (fun z => Kr S (kp S V a) x (pt S z)) (fun z => Kr S (kp S V a) y (pt S z)) := by
  obtain ⟨D1, h1⟩ := val S (kp S V a) (kp S V (m + a + 1))
  obtain ⟨D2, h2⟩ := val S (kp S V m) (kp S V a)
  refine ⟨D1 + D2, fun D w l hD hx x y => ?_⟩
  have e1 : Kr S (kp S V (a + (m + a + 1) + 1)) x y = Kr S (cmp S (kp S V a) (kp S V (m + a + 1))) x y := kp_add S V (m + a + 1) a x.1 y.1 x.2.1 y.2.1 x.2.2 y.2.2
  have e2 : ∀ z : Pt S, Kr S (kp S V (m + a + 1)) z y = Kr S (cmp S (kp S V m) (kp S V a)) z y := fun z => kp_add S V a m z.1 y.1 z.2.1 y.2.1 z.2.2 y.2.2
  rw [e1, h1 D w l (Nat.le_trans (Nat.le_add_right D1 D2) hD) hx x y]
  refine CellLoss.sm_cg ratR _ _ (fun z => ?_) (ln l S)
  rw [e2, h2 D w l (Nat.le_trans (Nat.le_add_left D2 D1) hD) hx (pt S z) y]
  refine Eq.trans ?_ ((CellLoss.sm_sc ratR (ratR.mul (wn w S z) (Kr S (kp S V a) x (pt S z)))
    (fun z' => ratR.mul (wn w S z') (ratR.mul (Kr S (kp S V m) (pt S z) (pt S z')) (Kr S (kp S V a) (pt S z') y))) (ln l S)).symm.trans
    (CellLoss.sm_cg ratR _ _ (fun z' => ?_) (ln l S)))
  · generalize sm ratR (fun z' => ratR.mul (wn w S z') (ratR.mul (Kr S (kp S V m) (pt S z) (pt S z')) (Kr S (kp S V a) (pt S z') y))) (ln l S) = s
    generalize wn w S z = r
    generalize Kr S (kp S V a) x (pt S z) = r'
    lib_ring
  · have s : Kr S (kp S V a) (pt S z') y = Kr S (kp S V a) y (pt S z') := kp_sym S V hV a (pt S z').1 y.1 (pt S z').2.1 y.2.1 (pt S z').2.2 y.2.2
    rw [s]
    show ratR.mul (ratR.mul (wn w S z) (Kr S (kp S V a) x (pt S z))) (ratR.mul (wn w S z') (ratR.mul (Kr S (kp S V m) (pt S z) (pt S z')) (Kr S (kp S V a) y (pt S z')))) =
      ratR.mul (ratR.mul (Kr S (kp S V a) x (pt S z)) (ratR.mul (ratR.mul (wn w S z) (Kr S (kp S V m) (pt S z) (pt S z'))) (wn w S z'))) (Kr S (kp S V a) y (pt S z'))
    generalize wn w S z = r1
    generalize wn w S z' = r2
    generalize Kr S (kp S V a) x (pt S z) = r3
    generalize Kr S (kp S V m) (pt S z) (pt S z') = r4
    generalize Kr S (kp S V a) y (pt S z') = r5
    lib_ring

/-- the outer kernel at the points -/
def Ou (S : Nat) (V : MP) (a : Nat) (y z : SliceGp.Cf ratR S) : Q := Kr S (kp S V a) (pt S y) (pt S z)

/-- **the loss of the slice from the comparison on cells** -/
theorem loss (S : Nat) (V : MP) (hV : Sy S V) (a m : Nat) : ∃ D0, ∀ D (w : Un ratR → Q) (l : List (Un ratR)), D0 ≤ D → Exa w l D → (∀ u, ratO.le ratR.zero (w u)) →
    (∀ x y : Pt S, ratO.le ratR.zero (Kr S (kp S V a) x y)) → (∀ x y : Pt S, ratO.le ratR.zero (Kr S (kp S V m) x y)) →
    ∀ (L : List (List (SliceGp.Cf ratR S))), li (fun c => c) L = ln l S →
    ∀ (u : List (SliceGp.Cf ratR S) → SliceGp.Cf ratR S → Q) (U : List (SliceGp.Cf ratR S) → SliceGp.Cf ratR S → Q)
      (G v : List (SliceGp.Cf ratR S) → SliceGp.Cf ratR S → SliceGp.Cf ratR S → Q) (B : Q),
    FibCel.Cmp ratR ratO (ln l S) (Md S w (kp S V m)) (Ou S V a) (wn w S) L u U G B →
    ∀ (c k : Q), ratO.le ratR.zero c → ratO.le ratR.zero k → ratR.mul k c = ratR.one → (∀ i y z, ratO.le ratR.zero (v i y z)) →
    (∀ i y z, ratR.mul (v i y z) (ratR.add c (G i y z)) = ratR.one) → ratO.le (ratR.mul k B) ratR.one →
    ratO.le (ratR.mul
        (ratR.mul (ratR.add ratR.one (ratR.neg (ratR.mul k B))) (CellLoss.tr ratR (wn w S) (fun y y' => Kr S (kp S V (a + (m + a + 1) + 1)) (pt S y) (pt S y')) (ln l S)))
        (ratR.mul (ratR.add ratR.one (ratR.neg (ratR.mul k B))) (CellLoss.tr ratR (wn w S) (fun y y' => Kr S (kp S V (a + (m + a + 1) + 1)) (pt S y) (pt S y')) (ln l S))))
      (ratR.mul (ratR.mul (ratR.mul (ratR.mul c c) (ratR.mul c c)) (cN ratR L.length))
        (CellLoss.hs ratR (wn w S) (fun y y' => Kr S (kp S V (a + (m + a + 1) + 1)) (pt S y) (pt S y')) (ln l S))) := by
  obtain ⟨D0, q⟩ := thr S V hV a m
  refine ⟨D0, fun D w l hD hx w0 a0 m0 L hL u U G v B H c k c0 k0 hk v0 hv d1 => ?_⟩
  have e : ∀ y y' : SliceGp.Cf ratR S, Kr S (kp S V (a + (m + a + 1) + 1)) (pt S y) (pt S y') = mk3 ratR (ln l S) (Md S w (kp S V m)) (Ou S V a y) (Ou S V a y') :=
    fun y y' => q D w l hD hx (pt S y) (pt S y')
  have t : CellLoss.tr ratR (wn w S) (fun y y' => Kr S (kp S V (a + (m + a + 1) + 1)) (pt S y) (pt S y')) (ln l S) =
      CellLoss.tr ratR (wn w S) (fun y y' => mk3 ratR (ln l S) (Md S w (kp S V m)) (Ou S V a y) (Ou S V a y')) (ln l S) :=
    CellLoss.sm_cg ratR _ _ (fun y => congrArg (ratR.mul (wn w S y)) (e y y)) (ln l S)
  have h : CellLoss.hs ratR (wn w S) (fun y y' => Kr S (kp S V (a + (m + a + 1) + 1)) (pt S y) (pt S y')) (ln l S) =
      CellLoss.hs ratR (wn w S) (fun y y' => mk3 ratR (ln l S) (Md S w (kp S V m)) (Ou S V a y) (Ou S V a y')) (ln l S) :=
    CellLoss.sm_cg ratR _ _ (fun y => CellLoss.sm_cg ratR _ _ (fun y' => congrArg (fun s => ratR.mul (ratR.mul (wn w S y) (wn w S y')) (ratR.mul s s)) (e y y')) (ln l S)) (ln l S)
  rw [t, h]
  have r := FibCel.main ratR ratO (ln l S) (Md S w (kp S V m)) (Ou S V a) (wn w S) L (GaussPos.one_nn ratR ratO)
    (fun z z' => ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (wn_nn w w0 S z) (m0 _ _)) (wn_nn w w0 S z')) (fun y z => a0 _ _) (fun y => wn_nn w w0 S y) u U G v B H c k c0 k0 hk v0 hv d1
  rw [hL] at r
  exact r

end SliceThr
#print axioms SliceThr.val
#print axioms SliceThr.thr
#print axioms SliceThr.loss
