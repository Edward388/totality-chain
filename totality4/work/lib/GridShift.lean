/-
  lib/GridShift.lean — T46 shared library (G1374k, L3 tools): moving between grid sums with shifted or padded index ranges.

    gs_pad_row     c (M+1) j = 0 for j ≤ M'  ⇒  gs c F G M M' = gs c F G (M+1) M'
    gs_pad_col     c i (M'+1) = 0 for i ≤ M  ⇒  gs c F G M M' = gs c F G M (M'+1)
    gs_transpose   Σ_(a ≤ M) Σ_(b ≤ M') k a b · (G a · F b) = gs (fun x y => k y x) F G M' M
    shift_uv       Σ_(a ≤ n+1) Σ_(b ≤ m) [1 ≤ a] k a b · (F (a−1) · G (b+1)) = gs (fun x y => [1 ≤ y] k (x+1) (y−1)) F G n (m+1)
  ([p] = LibGridSym8.ind K (decide p).) Lean 4 core only, proofs by hand, no axioms.
-/
import lib.GridSym8
import lib.QBinom

namespace LibGridShift
open DetChain LibRing LibSum LibSemi LibGridSym LibGridSym8

variable {R : Type} (K : CRing R)

theorem gs_pad_row (c : Nat → Nat → R) (F G : Nat → R) (M M' : Nat) (h : ∀ j, j ≤ M' → c (M + 1) j = K.zero) :
    gs K c F G M M' = gs K c F G (M + 1) M' := by
  unfold gs
  refine Eq.symm (Eq.trans (sum_rng_succ (toSemi K) _ (M + 1)) ?_)
  have z : sum (toSemi K) (fun j => K.mul (c (M + 1) j) (K.mul (F (M + 1)) (G j))) (rng (M' + 1)) = K.zero := by
    refine Eq.trans (sum_ext_mem (toSemi K) _ (fun _ => K.zero) _ (fun j hj => ?_)) (sum_zero (toSemi K) _)
    show K.mul (c (M + 1) j) _ = K.zero
    rw [h j (Nat.le_of_lt_succ (LibBinom.mem_rng hj))]; lib_ring
  show K.add _ (sum (toSemi K) (fun j => K.mul (c (M + 1) j) (K.mul (F (M + 1)) (G j))) (rng (M' + 1))) = _
  rw [z]; lib_ring

theorem gs_pad_col (c : Nat → Nat → R) (F G : Nat → R) (M M' : Nat) (h : ∀ i, i ≤ M → c i (M' + 1) = K.zero) :
    gs K c F G M M' = gs K c F G M (M' + 1) := by
  unfold gs
  apply sum_ext_mem (toSemi K) _ _ _ (fun i hi => ?_)
  refine Eq.symm (Eq.trans (sum_rng_succ (toSemi K) _ (M' + 1)) ?_)
  show K.add _ (K.mul (c i (M' + 1)) _) = _
  rw [h i (Nat.le_of_lt_succ (LibBinom.mem_rng hi))]; lib_ring

theorem gs_transpose (k : Nat → Nat → R) (F G : Nat → R) (M M' : Nat) :
    sum (toSemi K) (fun a => sum (toSemi K) (fun b => K.mul (k a b) (K.mul (G a) (F b))) (rng (M' + 1))) (rng (M + 1))
      = gs K (fun x y => k y x) F G M' M := by
  unfold gs
  rw [sum_swap (toSemi K)]
  exact sum_ext (toSemi K) _ _ (fun x => sum_ext (toSemi K) _ _ (fun y => by
    show K.mul (k y x) (K.mul (G y) (F x)) = K.mul (k y x) (K.mul (F x) (G y))
    rw [K.mul_comm (G y)]) _) _

theorem ind_zero_le : ind K (decide (1 ≤ 0)) = K.zero := rfl

theorem ind_succ_le (x : Nat) : ind K (decide (1 ≤ x + 1)) = K.one := by
  rw [decide_eq_true (Nat.succ_le_succ (Nat.zero_le x))]; rfl

theorem shift_uv (k : Nat → Nat → R) (F G : Nat → R) (n m : Nat) :
    sum (toSemi K) (fun a => sum (toSemi K) (fun b => K.mul (ind K (decide (1 ≤ a))) (K.mul (k a b) (K.mul (F (a - 1)) (G (b + 1))))) (rng (m + 1))) (rng (n + 2))
      = gs K (fun x y => K.mul (ind K (decide (1 ≤ y))) (k (x + 1) (y - 1))) F G n (m + 1) := by
  unfold gs
  rw [LibQBinom.sum_head K _ (n + 1)]
  have z : sum (toSemi K) (fun b => K.mul (ind K (decide (1 ≤ 0))) (K.mul (k 0 b) (K.mul (F (0 - 1)) (G (b + 1))))) (rng (m + 1)) = K.zero := by
    refine Eq.trans (sum_ext (toSemi K) _ (fun _ => K.zero) (fun b => ?_) _) (sum_zero (toSemi K) _)
    show K.mul (ind K (decide (1 ≤ 0))) _ = K.zero
    rw [ind_zero_le]; lib_ring
  rw [z, show ∀ t : R, K.add K.zero t = t from fun t => by lib_ring]
  apply sum_ext (toSemi K) _ _ (fun x => ?_)
  show _ = sum (toSemi K) (fun y => K.mul (K.mul (ind K (decide (1 ≤ y))) (k (x + 1) (y - 1))) (K.mul (F x) (G y))) (rng (m + 1 + 1))
  rw [LibQBinom.sum_head K _ (m + 1), ind_zero_le, show ∀ u v t : R, K.add (K.mul (K.mul K.zero u) v) t = t from fun u v t => by lib_ring]
  exact sum_ext (toSemi K) _ _ (fun b => by
    show K.mul (ind K (decide (1 ≤ x + 1))) (K.mul (k (x + 1) b) (K.mul (F (x + 1 - 1)) (G (b + 1))))
      = K.mul (K.mul (ind K (decide (1 ≤ b + 1))) (k (x + 1) (b + 1 - 1))) (K.mul (F x) (G (b + 1)))
    rw [ind_succ_le, ind_succ_le, show x + 1 - 1 = x from rfl, show b + 1 - 1 = b from rfl]; lib_ring) _

end LibGridShift

#print axioms LibGridShift.gs_pad_row
#print axioms LibGridShift.gs_pad_col
#print axioms LibGridShift.gs_transpose
#print axioms LibGridShift.shift_uv

#print axioms LibGridShift.ind_zero_le
#print axioms LibGridShift.ind_succ_le
