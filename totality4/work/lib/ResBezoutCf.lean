/-
  lib/ResBezoutCf.lean — T46 shared library: the resultant lies in the ideal (f, g), coefficientwise
  (any commutative ring).  With u, v read off the first row of the adjugate of the Sylvester matrix:
    u f + v g = Res_n(f, g)   as coefficient lists (|u| = n, |v| = m, deg f ≤ m, deg g ≤ n, n + m > 0).
  lib/SylvRes.sylv_bezout has the same identity after evaluation at a point; here it is an identity of
  polynomials (lib/ResZeroCommon.sylv_col_sum + lib/Adjugate.adjL_left).
    sylv_far       S_(i,c) = 0 for c ≥ n + m
    res_bezout_cf  the theorem
    demo_rbc2/3    Int example: the coefficients u, v and the identity, by rfl
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ResZeroCommon

namespace LibResBezoutCf
open DetChain LibRing LibSum LibSemi LibDet LibPoly LibDetPolyList LibSylvRes LibResTop LibCfMul LibResZeroCommon LibMat LibAdj

variable {R : Type} (K : CRing R)

theorem sylv_far (n m : Nat) (f g : List R) (hf : f.length ≤ m + 1) (hg : g.length ≤ n + 1) (i c : Nat)
    (hi : i < n + m) (hc : n + m ≤ c) : sylv K n f g i c = K.zero := by
  cases Nat.lt_or_ge i n with
  | inl hin =>
    rw [row_f K n f g i c hin]
    exact cf_ge K _ c (by
      rw [len_zeros_app]
      exact Nat.le_trans (Nat.add_le_add_left hf i)
        (Nat.le_trans (Nat.le_trans (Nat.le_of_eq (by lib_nat)) (Nat.add_le_add_right hin m)) hc))
  | inr hin =>
    obtain ⟨j, hj⟩ := Nat.le.dest hin
    rw [← hj] at hi
    have hjm : j < m := Nat.lt_of_add_lt_add_left hi
    rw [← hj, row_g]
    exact cf_ge K _ c (by
      rw [len_zeros_app]
      exact Nat.le_trans (Nat.add_le_add_left hg j)
        (Nat.le_trans (Nat.le_of_eq (by lib_nat)) (Nat.le_trans (Nat.add_le_add_left hjm n) hc)))

/-- **u f + v g = Res_n(f, g)** as polynomials (|u| = n, |v| = m). -/
theorem res_bezout_cf (n m : Nat) (f g : List R) (hf : f.length ≤ m + 1) (hg : g.length ≤ n + 1) (hN : 0 < n + m) :
    ∀ c, cf K (addP K (mulP K (vl (fun i => adjL K (n + m) (sylv K n f g) 0 i) n) f)
        (mulP K (vl (fun j => adjL K (n + m) (sylv K n f g) 0 (n + j)) m) g)) c
      = cf K [det K (n + m) (sylv K n f g)] c := by
  intro c
  rw [← sylv_col_sum K n m f g (fun i => adjL K (n + m) (sylv K n f g) 0 i) c]
  cases Nat.lt_or_ge c (n + m) with
  | inl hc =>
    have e := adjL_left K (n + m) (sylv K n f g) 0 c hN hc
    refine e.trans ?_
    cases c with
    | zero => show K.mul K.one _ = det K (n + m) (sylv K n f g); lib_ring
    | succ c => show K.mul K.zero _ = K.zero; lib_ring
  | inr hc =>
    rw [LibResMulB.sum_none K _ _ (fun i hi => by
      show K.mul _ (sylv K n f g i c) = K.zero
      rw [sylv_far K n m f g hf hg i c hi hc]; lib_ring)]
    cases c with
    | zero => exact absurd hc (Nat.not_le_of_gt hN)
    | succ c => rfl

theorem demo_rbc : det LibInt.intR (1 + 2) (sylv LibInt.intR 1 [1, 0, 1] [-2, 1]) = 5 := by rfl

/-- The Bezout coefficients themselves: for f = x² + 1, g = x − 2, u f + v g = 5 with u = (1), v = (−x − 2). -/
theorem demo_rbc2 : (vl (fun i => adjL LibInt.intR (1 + 2) (sylv LibInt.intR 1 [1, 0, 1] [-2, 1]) 0 i) 1,
      vl (fun j => adjL LibInt.intR (1 + 2) (sylv LibInt.intR 1 [1, 0, 1] [-2, 1]) 0 (1 + j)) 2) = ([1], [-2, -1]) := by
  rfl

theorem demo_rbc3 : addP LibInt.intR (mulP LibInt.intR [1] [1, 0, 1]) (mulP LibInt.intR [-2, -1] [-2, 1]) = [5, 0, 0] := by
  rfl

end LibResBezoutCf

#print axioms LibResBezoutCf.sylv_far
#print axioms LibResBezoutCf.res_bezout_cf
#print axioms LibResBezoutCf.demo_rbc
#print axioms LibResBezoutCf.demo_rbc2
#print axioms LibResBezoutCf.demo_rbc3
