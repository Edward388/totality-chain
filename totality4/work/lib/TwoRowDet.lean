/-
  lib/TwoRowDet.lean — T46 shared library, cycle 616 (G374b): determinant of a shifted identity matrix with two rows replaced.

  Any commutative ring, Z_i = minor I (i+1) (n×n), i, r < n, r ≠ i, c = cr i r:
    row_expand   det(setRow M k w) = Σ_{c<n} w_c det(setRow M k e_c)
    two_row      det(Z_i with row i := v, row r := w) = (−1)^i (v₀ w_c − v_c w₀)
  Lean 4 core only, no axioms.
-/
import lib.TwoRow

namespace LibTwoRowDet
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibDetDep LibCharLin LibTwoRow

variable {R : Type} (K : CRing R)

theorem comb_id (w : Nat → R) (n j : Nat) (hj : j < n) : comb K (idM K) w n j = w j := by
  show sum (toSemi K) (fun c => K.mul (w c) (idM K c j)) (rng n) = w j
  refine Eq.trans (sum_ext (toSemi K) _ (fun c => K.mul (indK (toSemi K) (decide (c = j))) (w c)) (fun c => by
    show K.mul (w c) (indK (toSemi K) (decide (c = j))) = _; generalize indK (toSemi K) (decide (c = j)) = d; lib_ring) _) ?_
  exact LibDetKernel.pick_rng K n j hj w

theorem row_expand (n : Nat) (M : Nat → Nat → R) (k : Nat) (hk : k < n) (w : Nat → R) :
    det K n (setRow M k w) = sum (toSemi K) (fun c => K.mul (w c) (det K n (setRow M k (idM K c)))) (rng n) := by
  rw [← LibDetExpand.det_setRow_lin K n M (idM K) k hk w n]
  exact det_ext K n _ _ (fun ρ j _ hj => by
    cases Nat.decEq ρ k with
    | isTrue e => subst e; rw [sr_i, sr_i, comb_id K w n j hj]
    | isFalse e => rw [sr_o _ _ _ _ _ e, sr_o _ _ _ _ _ e])

def Z (i : Nat) : Nat → Nat → R := minor (idM K) (i + 1)

theorem cr_lt (n i r : Nat) (hi : i < n) (hr : r < n) : cr i r < n := by
  unfold cr; cases hb : Nat.blt r i
  · exact hr
  · exact Nat.lt_of_le_of_lt (bt hb) hi

theorem cr_ne0 (i r : Nat) (h : r ≠ i) : cr i r ≠ 0 := by
  unfold cr; cases hb : Nat.blt r i
  · intro e; have := bf hb; rw [show r = 0 from e] at this h
    exact h (Nat.le_antisymm this (Nat.zero_le i)).symm
  · intro e; exact Nat.noConfusion e

variable (n i r : Nat) (hi : i < n) (hr : r < n) (hir : r ≠ i)

include hi hr hir in
theorem G_cr (x : Nat → R) : det K n (S2 (Z K i) i r x (idM K (cr i r))) = K.mul (sg K i) (x 0) := by
  rw [← LibShiftDet.shift_det K i n x hi]
  exact det_ext K n _ _ (fun ρ j _ _ => by
    cases Nat.decEq ρ r with
    | isTrue e => subst e; rw [S2_r, sr_o _ _ _ _ _ hir]; exact (rowZ K i ρ j hir).symm
    | isFalse e =>
      cases Nat.decEq ρ i with
      | isTrue e' => subst e'; rw [S2_i _ _ _ _ _ (fun h => hir h.symm), sr_i]
      | isFalse e' => rw [S2_o _ _ _ _ _ _ _ e' e, sr_o _ _ _ _ _ e']; rfl)

include hi hr hir in
theorem G_other (x : Nat → R) (k : Nat) (hk : k < n) (h0 : k ≠ 0) (hc : k ≠ cr i r) :
    det K n (S2 (Z K i) i r x (idM K k)) = K.zero := by
  cases k with
  | zero => exact absurd rfl h0
  | succ k' =>
    let ρ := cond (Nat.blt k' i) k' (k' + 1)
    have hcr : cr i ρ = k' + 1 := by
      show cond (Nat.blt (cond (Nat.blt k' i) k' (k' + 1)) i) (cond (Nat.blt k' i) k' (k' + 1) + 1) (cond (Nat.blt k' i) k' (k' + 1)) = k' + 1
      cases hb : Nat.blt k' i
      · show cond (Nat.blt (k' + 1) i) (k' + 1 + 1) (k' + 1) = k' + 1
        rw [LibDetAlt.blt_false (Nat.le_trans (bf hb) (Nat.le_succ k'))]; rfl
      · show cond (Nat.blt k' i) (k' + 1) k' = k' + 1; rw [hb]; rfl
    have hρi : ρ ≠ i := by
      show cond (Nat.blt k' i) k' (k' + 1) ≠ i
      cases hb : Nat.blt k' i
      · intro e; have := bf hb; rw [← show k' + 1 = i from e] at this; exact Nat.not_succ_le_self k' this
      · intro e; have := bt hb; rw [show k' = i from e] at this; exact Nat.lt_irrefl _ this
    have hρr : ρ ≠ r := fun e => hc (by rw [← e]; exact hcr.symm)
    have hρn : ρ < n := by
      show cond (Nat.blt k' i) k' (k' + 1) < n
      cases Nat.blt k' i
      · exact hk
      · exact Nat.lt_trans (Nat.lt_succ_self k') hk
    exact LibDetRowOp.det_eq_rows' K n _ ρ r hρr hρn hr (fun j => by
      rw [S2_o _ _ _ _ _ _ _ hρi hρr, S2_r]
      show minor (idM K) (i + 1) ρ j = _
      rw [rowZ K i ρ j hρi, hcr])

include hi hr hir in
theorem G_e0 : det K n (S2 (Z K i) i r (idM K 0) (idM K 0)) = K.zero :=
  same K n _ i r hi hr (fun h => hir h.symm) _

include hi hr hir in
theorem col_pick (x : Nat → R) (H : Nat → R) (hcr : H (cr i r) = sg K i)
    (h0 : H 0 = K.zero) (ho : ∀ k, k < n → k ≠ 0 → k ≠ cr i r → H k = K.zero) :
    sum (toSemi K) (fun c => K.mul (x c) (H c)) (rng n) = K.mul (sg K i) (x (cr i r)) := by
  refine Eq.trans (sum_ext_mem (toSemi K) _ (fun c => K.mul (indK (toSemi K) (decide (c = cr i r))) (K.mul (sg K i) (x c))) _ (fun c hc => by
    have hc' := LibBinom.mem_rng hc
    cases Nat.decEq c (cr i r) with
    | isTrue e => rw [decide_eq_true e, e, hcr]; show _ = K.mul K.one _; generalize sg K i = s; lib_ring
    | isFalse e =>
      rw [decide_eq_false e]
      have hz : H c = K.zero := by
        cases Nat.decEq c 0 with
        | isTrue e0 => rw [e0]; exact h0
        | isFalse e0 => exact ho c hc' e0 e
      rw [hz]; show _ = K.mul K.zero _; lib_ring)) ?_
  exact LibDetKernel.pick_rng K n (cr i r) (cr_lt n i r hi hr) (fun c => K.mul (sg K i) (x c))

include hi hr hir in
theorem G_zero (x : Nat → R) :
    det K n (S2 (Z K i) i r x (idM K 0)) = K.neg (K.mul (sg K i) (x (cr i r))) := by
  rw [swap_rows K n _ i r hi hr (fun h => hir h.symm)]
  show K.neg (det K n (setRow (setRow (Z K i) i (idM K 0)) r x)) = _
  rw [row_expand K n _ r hr x]
  refine congrArg K.neg (col_pick K n i r hi hr hir x _ ?_ ?_ ?_)
  · show det K n (S2 (Z K i) i r (idM K 0) (idM K (cr i r))) = sg K i
    rw [G_cr K n i r hi hr hir]; show K.mul (sg K i) K.one = _; generalize sg K i = s; lib_ring
  · exact G_e0 K n i r hi hr hir
  · intro k hk h0 hc; exact G_other K n i r hi hr hir _ k hk h0 hc

include hi hr hir in
/-- **det(Z_i with row i := v, row r := w) = (−1)^i (v₀ w_c − v_c w₀).** -/
theorem two_row (v w : Nat → R) :
    det K n (S2 (Z K i) i r v w) = K.mul (sg K i) (K.add (K.mul (v 0) (w (cr i r))) (K.neg (K.mul (v (cr i r)) (w 0)))) := by
  show det K n (setRow (setRow (Z K i) i v) r w) = _
  rw [row_expand K n _ r hr w]
  have hpt : ∀ c, c ∈ rng n → K.mul (w c) (det K n (setRow (setRow (Z K i) i v) r (idM K c)))
      = K.add (K.mul (indK (toSemi K) (decide (c = cr i r))) (K.mul (K.mul (sg K i) (v 0)) (w c)))
          (K.mul (indK (toSemi K) (decide (c = 0))) (K.mul (K.neg (K.mul (sg K i) (v (cr i r)))) (w c))) := by
    intro c hc
    have hc' := LibBinom.mem_rng hc
    show K.mul (w c) (det K n (S2 (Z K i) i r v (idM K c))) = _
    cases Nat.decEq c (cr i r) with
    | isTrue e =>
      rw [decide_eq_true e, decide_eq_false (fun e0 => cr_ne0 i r hir (e ▸ e0)), e, G_cr K n i r hi hr hir]
      show _ = K.add (K.mul K.one _) (K.mul K.zero _); generalize sg K i = s; lib_ring
    | isFalse e =>
      rw [decide_eq_false e]
      cases Nat.decEq c 0 with
      | isTrue e0 =>
        rw [decide_eq_true e0, e0, G_zero K n i r hi hr hir]
        show _ = K.add (K.mul K.zero _) (K.mul K.one _); generalize sg K i = s; lib_ring
      | isFalse e0 =>
        rw [decide_eq_false e0, G_other K n i r hi hr hir v c hc' e0 e]
        show _ = K.add (K.mul K.zero _) (K.mul K.zero _); lib_ring
  rw [sum_ext_mem (toSemi K) _ _ _ hpt]
  refine Eq.trans (LibSum.sum_add (toSemi K) _ _ _) ?_
  rw [LibDetKernel.pick_rng K n (cr i r) (cr_lt n i r hi hr) (fun c => K.mul (K.mul (sg K i) (v 0)) (w c)),
    LibDetKernel.pick_rng K n 0 (Nat.lt_of_le_of_lt (Nat.zero_le i) hi) (fun c => K.mul (K.neg (K.mul (sg K i) (v (cr i r)))) (w c))]
  show K.add _ _ = _; generalize sg K i = s; lib_ring

end LibTwoRowDet

#print axioms LibTwoRowDet.two_row

#print axioms LibTwoRowDet.comb_id
#print axioms LibTwoRowDet.row_expand
#print axioms LibTwoRowDet.cr_lt
#print axioms LibTwoRowDet.cr_ne0
#print axioms LibTwoRowDet.G_cr
#print axioms LibTwoRowDet.G_other
#print axioms LibTwoRowDet.G_e0
#print axioms LibTwoRowDet.col_pick
#print axioms LibTwoRowDet.G_zero
