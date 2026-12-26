/-
  ym/CutRow — T45, MK-start: one row of a bond-moving product when the order against the reference is known only below a level.
  The Wilson list lies above every heat list from some level on, so it is not below a two-slope reference in ratio order.  Below
  the level it is.  This file keeps the ratio order below the level S and treats everything from S on as an additive error,
  which the fixed gain 1 + μ of the reference row (ym/TwoSlopeSmall.all_ex) absorbs.
    dbl_cut     a product coefficient of the first S + d terms exceeds that of the first S terms by at most 2 C Σ_{S ≤ j < S+d} y_j,
                C a bound for the sum of all terms
    row_abs     the algebra: order below the level, gain 1 + μ of the reference, error e with (1+μ) a e ≤ μ q A₁
    row_cut     **X agrees below S with a list X₁ ≼ B, and B has a row with gain 1 + μ: then the row of the full product X·X
                satisfies a A_{n+1} ≤ q A_n, as soon as the part of X from S on is small against the row**
  Status: the smallness of the part from S on is a hypothesis here; for the Wilson weight it is supported by multiprecision runs
  (work/cert/A/mkdec/wilson_env.py), not proved.  Lean 4 core only, no axioms.
-/
import ym.TwoSlopeSmall

namespace CutRow

open YMChain LinkIntegral SU2Char HeatPair MigdalCone TwoParent

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

section cut
variable (h1 : O.le K.zero K.one) (y : Nat → R) (hy : ∀ j, O.le K.zero (y j)) (C : R) (hC : ∀ N, O.le (QBinom.sumN K y N) C)

include h1 hy hC in
/-- **the terms from S on change a product coefficient by at most 2 C times their sum** -/
theorem dbl_cut (m S : Nat) : ∀ d, O.le (dbl K y (S + d) m)
    (K.add (dbl K y S m) (K.mul (K.mul (cN K 2) C) (QBinom.sumN K (fun i => y (S + i)) d)))
  | 0 => R2aAbs.leq K O _ _ (by
      show dbl K y S m = K.add (dbl K y S m) (K.mul (K.mul (cN K 2) C) K.zero)
      generalize dbl K y S m = p
      generalize cN K 2 = t
      lib_ring)
  | d + 1 => by
    have ih := dbl_cut m S d
    have s := TwoSlopeLow.dbl_step K O h1 y hy m (S + d)
    have b := O.mul_nonneg _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 2) (hy (S + d))) (UVRec.to_sub K O _ _ (hC (S + d + 1)))
    show O.le (dbl K y (S + d + 1) m)
      (K.add (dbl K y S m) (K.mul (K.mul (cN K 2) C) (K.add (QBinom.sumN K (fun i => y (S + i)) d) (y (S + d)))))
    refine UVRec.of_cert K O _ _ _ (UVRec.nn_add K O _ _ (UVRec.nn_add K O _ _ (UVRec.to_sub K O _ _ ih) (UVRec.to_sub K O _ _ s)) b) ?_
    generalize dbl K y (S + d + 1) m = p2
    generalize dbl K y (S + d) m = p1
    generalize dbl K y S m = p0
    generalize QBinom.sumN K (fun i => y (S + i)) d = t
    generalize QBinom.sumN K y (S + d + 1) = u
    generalize y (S + d) = v
    generalize cN K 2 = w
    lib_ring
end cut

/-- the algebra of one row -/
theorem row_abs (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (μ a q e A1 A0 X1 X0 B1 B0 : R) (hμ : O.le K.zero μ)
    (ha : O.le K.zero a) (hq : O.le K.zero q) (hX : O.le K.zero X0) (hB : YMChain.Pos K O B0)
    (ord : O.le (K.mul X1 B0) (K.mul X0 B1)) (gain : O.le (K.mul (K.mul (K.add K.one μ) a) B1) (K.mul q B0))
    (hA1 : O.le A1 (K.add X1 e)) (hA0 : O.le X0 A0) (he : O.le (K.mul (K.mul (K.add K.one μ) a) e) (K.mul μ (K.mul q X0))) :
    O.le (K.mul a A1) (K.mul q A0) := by
  have m1 := UVRec.nn_add K O _ _ h1 hμ
  have m1a := O.mul_nonneg _ _ m1 ha
  have pm : YMChain.Pos K O (K.add K.one μ) := TwoSlopeSmall.pos_ge K O K.one _ ⟨h1, h10⟩
    (UVRec.of_cert K O _ _ _ hμ (by lib_ring))
  -- (1+μ) a X1 ≤ q X0
  have s1 : O.le K.zero (K.add (K.mul q X0) (K.neg (K.mul (K.mul (K.add K.one μ) a) X1))) := by
    apply B2Box.nn_cancel K O B0 _ hB
    refine O.le_trans _ _ _ (UVRec.nn_add K O _ _ (O.mul_nonneg _ _ m1a (UVRec.to_sub K O _ _ ord))
      (O.mul_nonneg _ _ hX (UVRec.to_sub K O _ _ gain))) (R2aAbs.leq K O _ _ ?_)
    lib_ring
  apply VThetaLo.le_of_sub_nn K O
  apply B2Box.nn_cancel K O (K.add K.one μ) _ pm
  refine O.le_trans _ _ _ (UVRec.nn_add K O _ _ (UVRec.nn_add K O _ _ (UVRec.nn_add K O _ _ s1 (UVRec.to_sub K O _ _ he))
    (O.mul_nonneg _ _ m1a (UVRec.to_sub K O _ _ hA1))) (O.mul_nonneg _ _ (O.mul_nonneg _ _ m1 hq) (UVRec.to_sub K O _ _ hA0)))
    (R2aAbs.leq K O _ _ ?_)
  lib_ring

/-- **one row of the full product, from the order below the level S = N + 2 and a small rest** -/
theorem row_cut (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X X1 B : List R) (N d n : Nat)
    (hX : ∀ j, O.le K.zero (co K X j)) (lX : X.length = N + 1 + d + 1) (lX1 : X1.length = N + 2) (lB : B.length = N + 2)
    (gX1 : L1Full.Good K O X1) (gB : L1Full.Good K O B) (agree : ∀ j, j < N + 2 → co K X1 j = co K X j)
    (hb : FlowCmp.Below K O X1 B) (C : R) (hC : ∀ M, O.le (QBinom.sumN K (co K X) M) C) (μ a q : R) (hμ : O.le K.zero μ)
    (ha : O.le K.zero a) (hq : O.le K.zero q) (hB : YMChain.Pos K O (cgc K B B n))
    (gain : O.le (K.mul (K.mul (K.add K.one μ) a) (cgc K B B (n + 1))) (K.mul q (cgc K B B n)))
    (small : O.le (K.mul (K.mul (K.add K.one μ) a) (K.mul (K.mul (cN K 2) C) (QBinom.sumN K (fun i => co K X (N + 2 + i)) d)))
      (K.mul μ (K.mul q (cgc K X1 X1 n)))) :
    O.le (K.mul a (cgc K X X (n + 1))) (K.mul q (cgc K X X n)) := by
  obtain ⟨g, gd, gn, gx⟩ := hb
  have ord := HeatL1All.l1_all K O F X1 B gX1 gB N lX1 lB g gd gn gx n
  have e : ∀ m, cgc K X1 X1 m = dbl K (co K X) (N + 2) m := fun m =>
    (TwoParent.cgc_dbl K X1 (N + 1) m lX1).trans (TwoParent.dbl_ext K _ _ (N + 1 + 1) m agree)
  have eX : ∀ m, cgc K X X m = dbl K (co K X) (N + 2 + d) m := fun m => by
    rw [show N + 2 + d = N + 1 + d + 1 by lib_nat]
    exact TwoParent.cgc_dbl K X (N + 1 + d) m lX
  have u := dbl_cut K O h1 (co K X) hX C hC (n + 1) (N + 2) d
  have l := TwoSlopeLow.dbl_mono K O h1 (co K X) hX n (N + 2) d
  have p := TwoSlopeLow.dbl_nn K O h1 (co K X) hX n (N + 2)
  rw [← eX, ← e] at u l
  rw [← e] at p
  exact row_abs K O h1 h10 μ a q _ _ _ _ _ _ _ hμ ha hq p hB ord gain u l small

end CutRow

#print axioms CutRow.dbl_cut
#print axioms CutRow.row_abs
#print axioms CutRow.row_cut
