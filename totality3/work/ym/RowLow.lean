/-
  ym/RowLow — T45, MK-start: one row of a product for a list that halves at every step beyond a level.
  ym/CutRow.row_cut asks that the part above the level S is small against the row n of the product.  Here both sides are made
  explicit: the part above is at most 2 x_S (ym/WilsonHalf.halve_sum) and the row n = a + b is at least x_a x_b.
    row_low     x_a x_b ≤ (X·X)_{a+b} for a, b below the length
    row_half    **X below a reference B in ratio order under the level S, halving from S on, and
                (1+μ) α · 4 C x_S ≤ μ q · x_a x_b: then α A_{n+1} ≤ q A_n for n = a + b**
  What is left for the Wilson start is one numerical inequality between x_S and x_a x_b with a + b ≤ S.
  Lean 4 core only, no axioms.
-/
import ym.CutRow
import ym.WilsonHalf
import ym.HeatLower

namespace RowLow

open YMChain LinkIntegral SU2Char HeatPair MigdalCone TwoParent

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- **one pair bounds the row from below** -/
theorem row_low (h1 : O.le K.zero K.one) (y : Nat → R) (hy : ∀ j, O.le K.zero (y j)) (N a b : Nat) (ha : a < N) (hb : b < N) :
    O.le (K.mul (y a) (y b)) (dbl K y N (a + b)) := by
  have tn := TwoSlopeLow.tm_nn' K O h1 y hy (a + b)
  have p := TwoSlopeSmall.le_sum K O (tm K y (a + b) a) (tn a) N b hb
  have q := TwoSlopeSmall.le_sum K O (fun j => QBinom.sumN K (tm K y (a + b) j) N)
    (fun j => HeatLRPair.sumN_nn_lt K O _ _ (fun k _ => tn j k)) N a ha
  have e : tm K y (a + b) a b = K.mul (y a) (y b) := by
    show K.mul (cN K (Fusion.cg a b (a + b))) (K.mul (y a) (y b)) = _
    rw [HeatLower.cg_top1, SU2CharExp.cN_one, K.one_mul]
  rw [e] at p
  exact O.le_trans _ _ _ p q

/-- **one row of the full product, for a list that halves beyond the level S = N + 2** -/
theorem row_half (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X X1 B : List R) (N d a b : Nat)
    (hX : ∀ j, O.le K.zero (co K X j)) (lX : X.length = N + 1 + d + 1) (lX1 : X1.length = N + 2) (lB : B.length = N + 2)
    (gX1 : L1Full.Good K O X1) (gB : L1Full.Good K O B) (agree : ∀ j, j < N + 2 → co K X1 j = co K X j)
    (hb : FlowCmp.Below K O X1 B) (halve : ∀ j, N + 2 ≤ j → O.le (K.mul (cN K 2) (co K X (j + 1))) (co K X j))
    (C : R) (hC : ∀ M, O.le (QBinom.sumN K (co K X) M) C) (μ α q : R) (hμ : O.le K.zero μ)
    (hα : O.le K.zero α) (hq : O.le K.zero q) (hB : YMChain.Pos K O (cgc K B B (a + b)))
    (gain : O.le (K.mul (K.mul (K.add K.one μ) α) (cgc K B B (a + b + 1))) (K.mul q (cgc K B B (a + b))))
    (ha : a < N + 2) (hb' : b < N + 2)
    (small : O.le (K.mul (K.mul (K.add K.one μ) α) (K.mul (K.mul (cN K 2) C) (K.mul (cN K 2) (co K X (N + 2)))))
      (K.mul μ (K.mul q (K.mul (co K X a) (co K X b))))) :
    O.le (K.mul α (cgc K X X (a + b + 1))) (K.mul q (cgc K X X (a + b))) := by
  have C0 : O.le K.zero C := hC 0
  have c2 := B2Box.cN_nn K O h1 2
  have t := WilsonHalf.halve_sum K O (co K X) (N + 2) halve d
  have r := row_low K O h1 (co K X) hX (N + 2) a b ha hb'
  have e : cgc K X1 X1 (a + b) = dbl K (co K X) (N + 2) (a + b) :=
    (TwoParent.cgc_dbl K X1 (N + 1) (a + b) lX1).trans (TwoParent.dbl_ext K _ _ (N + 1 + 1) (a + b) agree)
  rw [← e] at r
  refine CutRow.row_cut K O F h1 h10 X X1 B N d (a + b) hX lX lX1 lB gX1 gB agree hb C hC μ α q hμ hα hq hB gain ?_
  have w1 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (UVRec.nn_add K O _ _ h1 hμ) hα) (O.mul_nonneg _ _ c2 C0)
  have s1 := O.mul_nonneg _ _ w1 (UVRec.to_sub K O _ _ t)
  have s2 := O.mul_nonneg _ _ w1 (O.mul_nonneg _ _ c2 (hX (N + 2 + d)))
  have s3 := O.mul_nonneg _ _ (O.mul_nonneg _ _ hμ hq) (UVRec.to_sub K O _ _ r)
  refine UVRec.of_cert K O _ _ _ (UVRec.nn_add K O _ _ (UVRec.nn_add K O _ _ (UVRec.nn_add K O _ _ s1 s2) s3) (UVRec.to_sub K O _ _ small)) ?_
  generalize QBinom.sumN K (fun i => co K X (N + 2 + i)) d = p1
  generalize co K X (N + 2 + d) = p2
  generalize co K X (N + 2) = p3
  generalize cgc K X1 X1 (a + b) = p4
  generalize co K X a = p5
  generalize co K X b = p6
  generalize cN K 2 = p7
  lib_ring

end RowLow

#print axioms RowLow.row_low
#print axioms RowLow.row_half
