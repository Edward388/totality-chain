/-
  ym/WilsonHalf — T45, MK-start: the part of the truncated Wilson list above a level is at most twice its first term.
  This is the first of the three quantities that ym/CutRow.row_cut needs (the sum of the part above the level).
    halve_sum   2 y_{j+1} ≤ y_j from S on gives Σ_{i<d} y_{S+i} + 2 y_{S+d} ≤ 2 y_S
    wc_ratio    (m+1) c_{m+1} ≤ t c_m for the Wilson coefficients, every truncation
    wl_ratio    the same for the normalised list, at every index
    wl_half     t ≤ T and 2T ≤ m + 1 give 2 x_{m+1} ≤ x_m
    wl_tail     **Σ_{i<d} x_{S+i} ≤ 2 x_S for every S ≥ 2T and every d**, uniform in the truncation and the length
  Lean 4 core only, no axioms.
-/
import ym.WilsonGood
import ym.B2Box
import ym.UVRec
import ym.RatioStep
import ym.VThetaLo

namespace WilsonHalf

open YMChain LinkIntegral SU2Char QBinom HeatPair SU2CharExp

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

theorem halve_sum (y : Nat → R) (S : Nat) (h : ∀ j, S ≤ j → O.le (K.mul (cN K 2) (y (j + 1))) (y j)) : ∀ d,
    O.le (K.add (sumN K (fun i => y (S + i)) d) (K.mul (cN K 2) (y (S + d)))) (K.mul (cN K 2) (y S))
  | 0 => TripleE.le_of_eq' K O _ _ (by
      show K.add K.zero (K.mul (cN K 2) (y S)) = K.mul (cN K 2) (y S)
      lib_ring)
  | d + 1 => by
    have ih := halve_sum y S h d
    have s := h (S + d) (Nat.le_add_right S d)
    show O.le (K.add (K.add (sumN K (fun i => y (S + i)) d) (y (S + d))) (K.mul (cN K 2) (y (S + d + 1)))) (K.mul (cN K 2) (y S))
    refine UVRec.of_cert K O _ _ _ (UVRec.nn_add K O _ _ (UVRec.to_sub K O _ _ ih) (UVRec.to_sub K O _ _ s)) ?_
    generalize sumN K (fun i => y (S + i)) d = a
    generalize y (S + d + 1) = b
    generalize y (S + d) = c
    generalize y S = e
    have c2 : cN K 2 = K.add K.one K.one := by
      show K.add K.one (K.add K.one K.zero) = K.add K.one K.one
      lib_ring
    rw [c2]
    lib_ring

/-- (m+1) c_{m+1} ≤ t c_m -/
theorem wc_ratio (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht0 : O.le K.zero t) (m Kk : Nat) :
    O.le (K.mul (cN K (m + 1)) (cS K O F t (m + 1) Kk)) (K.mul t (cS K O F t m Kk)) := by
  rw [WilsonTuranF.cS_eq K O F h1 h10 t (m + 1) Kk, WilsonTuranF.cS_eq K O F h1 h10 t m Kk]
  have a := O.mul_nonneg _ _ (B2Box.cN_nn K O h1 (m + 1)) (UVRec.to_sub K O _ _ (WilsonGood.A_ratio K O F h1 h10 t ht0 m Kk))
  refine UVRec.of_cert K O _ _ _ a ?_
  show K.add (K.mul t (K.mul (cN K (m + 1)) (WilsonTuranF.A K O F t m Kk)))
      (K.neg (K.mul (cN K (m + 1)) (K.mul (cN K (m + 2)) (WilsonTuranF.A K O F t (m + 1) Kk)))) = _
  lib_ring

theorem wl_nn (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht0 : O.le K.zero t) (htne : t ≠ K.zero) (Kk L j : Nat) :
    O.le K.zero (co K (WilsonCone.wl K O F t Kk L) j) := by
  unfold WilsonCone.wl
  cases Nat.lt_or_ge j L with
  | inl h =>
    rw [RatioStep.co_lmap K _ L 0 j h]
    exact O.mul_nonneg _ _ (WilsonGood.cS_nn K O F h1 h10 t ht0 _ _)
      (F.inv_pos _ (WilsonGood.cS_nn K O F h1 h10 t ht0 _ _) (WilsonGood.c_ne K O F h1 h10 t ht0 htne 0 Kk))
  | inr h =>
    rw [RatioStep.co_lmap_ge K _ L 0 j h]
    exact O.le_refl _

/-- **(m+1) x_{m+1} ≤ t x_m for the normalised list** -/
theorem wl_ratio (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht0 : O.le K.zero t) (htne : t ≠ K.zero) (Kk L m : Nat) :
    O.le (K.mul (cN K (m + 1)) (co K (WilsonCone.wl K O F t Kk L) (m + 1))) (K.mul t (co K (WilsonCone.wl K O F t Kk L) m)) := by
  cases Nat.lt_or_ge (m + 1) L with
  | inl h =>
    unfold WilsonCone.wl
    rw [RatioStep.co_lmap K _ L 0 (m + 1) h, RatioStep.co_lmap K _ L 0 m (Nat.lt_of_succ_lt h), Nat.zero_add, Nat.zero_add]
    have i0 := F.inv_pos _ (WilsonGood.cS_nn K O F h1 h10 t ht0 0 (Kk + 1)) (WilsonGood.c_ne K O F h1 h10 t ht0 htne 0 Kk)
    have a := O.mul_nonneg _ _ i0 (UVRec.to_sub K O _ _ (wc_ratio K O F h1 h10 t ht0 m (Kk + 1)))
    exact UVRec.of_cert K O _ _ _ a (by lib_ring)
  | inr h =>
    have a := O.mul_nonneg _ _ ht0 (wl_nn K O F h1 h10 t ht0 htne Kk L m)
    have z : co K (WilsonCone.wl K O F t Kk L) (m + 1) = K.zero := by
      unfold WilsonCone.wl
      exact RatioStep.co_lmap_ge K _ L 0 (m + 1) h
    rw [z]
    exact UVRec.of_cert K O _ _ _ a (by lib_ring)

/-- **beyond 2T the list halves at every step** -/
theorem wl_half (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht0 : O.le K.zero t) (htne : t ≠ K.zero) (T : Nat)
    (hT : 1 ≤ T) (ht : O.le t (cN K T)) (Kk L m : Nat) (hm : 2 * T ≤ m + 1) :
    O.le (K.mul (cN K 2) (co K (WilsonCone.wl K O F t Kk L) (m + 1))) (co K (WilsonCone.wl K O F t Kk L) m) := by
  have pT : YMChain.Pos K O (cN K T) := SU2CharExp.pos_of_ge_one K O h1 h10 _ hT
  have r := wl_ratio K O F h1 h10 t ht0 htne Kk L m
  have n0 := wl_nn K O F h1 h10 t ht0 htne Kk L m
  have n1 := wl_nn K O F h1 h10 t ht0 htne Kk L (m + 1)
  have c := SU2CharExp.cN_mono K O h1 _ _ hm
  rw [cN_mul] at c
  apply VThetaLo.le_of_sub_nn K O
  apply B2Box.nn_cancel K O (cN K T) _ pT
  refine O.le_trans _ _ _ (UVRec.nn_add K O _ _ (UVRec.nn_add K O _ _ (UVRec.to_sub K O _ _ r)
    (O.mul_nonneg _ _ n0 (UVRec.to_sub K O _ _ ht))) (O.mul_nonneg _ _ n1 (UVRec.to_sub K O _ _ c))) (TripleE.le_of_eq' K O _ _ ?_)
  generalize co K (WilsonCone.wl K O F t Kk L) (m + 1) = x1
  generalize co K (WilsonCone.wl K O F t Kk L) m = x0
  generalize cN K (m + 1) = c1
  generalize cN K T = c2
  generalize cN K 2 = c3
  lib_ring

/-- **the part above a level S ≥ 2T is at most twice its first term** -/
theorem wl_tail (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht0 : O.le K.zero t) (htne : t ≠ K.zero) (T : Nat)
    (hT : 1 ≤ T) (ht : O.le t (cN K T)) (Kk L S d : Nat) (hS : 2 * T ≤ S) :
    O.le (sumN K (fun i => co K (WilsonCone.wl K O F t Kk L) (S + i)) d) (K.mul (cN K 2) (co K (WilsonCone.wl K O F t Kk L) S)) := by
  have a := halve_sum K O (co K (WilsonCone.wl K O F t Kk L)) S (fun j hj =>
    wl_half K O F h1 h10 t ht0 htne T hT ht Kk L j (Nat.le_succ_of_le (Nat.le_trans hS hj))) d
  have b := O.mul_nonneg _ _ (B2Box.cN_nn K O h1 2) (wl_nn K O F h1 h10 t ht0 htne Kk L (S + d))
  refine UVRec.of_cert K O _ _ _ (UVRec.nn_add K O _ _ (UVRec.to_sub K O _ _ a) b) ?_
  generalize sumN K (fun i => co K (WilsonCone.wl K O F t Kk L) (S + i)) d = p
  generalize co K (WilsonCone.wl K O F t Kk L) (S + d) = q
  generalize co K (WilsonCone.wl K O F t Kk L) S = r
  generalize cN K 2 = c
  lib_ring

end WilsonHalf

#print axioms WilsonHalf.halve_sum
#print axioms WilsonHalf.wc_ratio
#print axioms WilsonHalf.wl_ratio
#print axioms WilsonHalf.wl_half
#print axioms WilsonHalf.wl_tail
