/-
  T330 piece 3475. found/Pnp3475 -- chain 3, step 18t-11h-20x(c5d-6): the formula measures are bounded by the code.
  The input conditions RT of the slot compiler (Pnp3473) ask for the fan-in, depth, size and token length of the
  formula f to be at most the input length. All of them are at most the length of the code encA f [] (Pnp821), which is
  part of the input: szA f + fanA f <= 2 |encA f []| (Pnp2374 sz_fan_enc), dpA f <= mz f <= |encA f []| (dp_mz with
  Pnp2374 mz_enc), and every token of tkA f (Pnp3023) is paid for by at least one code bit, so
  |tkA f r| + |s| <= |encA f s| + |r| (tk_enc, by mutual induction with the list case tkL_enc), hence
  |tkA f []| <= |encA f []| (tk_le_enc).
    * dp_mz, dpL_mz, dp_enc, tk_enc, tkL_enc, tk_le_enc, var_ar.
  CIC dependence: none.
-/
import found.Pnp2374
import found.Pnp3023
import lib.Semi
namespace Found.Pnp3475
set_option autoImplicit false
open Found.Pnp815 (AF AFL dpA dpL)
open Found.Pnp821 (encA encAL mz mzL)
open Found.Pnp3023 (tkA tkAL)
open Found.Pnp379 (max_le')

mutual
theorem dp_mz : forall f : AF, dpA f <= mz f
  | .var _ => Nat.le_refl 0
  | .neg f => Nat.le_succ_of_le (dp_mz f)
  | .andG l => Nat.succ_le_succ (dpL_mz l)
  | .orG l => Nat.succ_le_succ (dpL_mz l)
  | .modG _ l => Nat.succ_le_succ (dpL_mz l)
theorem dpL_mz : forall l : AFL, dpL l <= mzL l
  | .nil => Nat.le_refl 0
  | .cons f l => max_le' _ _ _ (Nat.le_succ_of_le (Nat.le_trans (dp_mz f) (Nat.le_add_right _ _)))
      (Nat.le_succ_of_le (Nat.le_trans (dpL_mz l) (Nat.le_add_left _ _)))
end

theorem dp_enc (f : AF) : dpA f <= (encA f []).length := Nat.le_trans (dp_mz f) (Found.Pnp2374.mz_enc f)

theorem var_ar (a b i : Nat) : a + 1 + b <= b + i + 1 + 1 + 1 + a := by
  have e : b + i + 1 + 1 + 1 + a = (a + 1 + b) + (i + 2) := by lib_nat
  rw [e]; exact Nat.le_add_right _ _

mutual
theorem tk_enc : forall (f : AF) (r : List (Nat × Nat)) (s : List Bool),
    (tkA f r).length + s.length <= (encA f s).length + r.length
  | .var i, r, s => by
    show r.length + 1 + s.length <= (Found.Pnp760.unA i s).length + 1 + 1 + r.length
    rw [Found.Pnp2321.len_unA_eq]
    exact var_ar r.length s.length i
  | .neg f, r, s => by
    show (tkA f ((1, 0) :: r)).length + s.length <= (encA f s).length + 1 + 1 + r.length
    refine Nat.le_trans (tk_enc f ((1, 0) :: r) s) ?_
    have e : (encA f s).length + 1 + 1 + r.length = ((encA f s).length + (r.length + 1)) + 1 := by lib_nat
    rw [e]; exact Nat.le_add_right _ _
  | .andG l, r, s => by
    show (tkAL l ((2, 0) :: r)).length + s.length <= (encAL l s).length + 1 + 1 + 1 + r.length
    refine Nat.le_trans (tkL_enc l ((2, 0) :: r) s) ?_
    have e : (encAL l s).length + 1 + 1 + 1 + r.length = ((encAL l s).length + (r.length + 1)) + 2 := by lib_nat
    rw [e]; exact Nat.le_add_right _ _
  | .orG l, r, s => by
    show (tkAL l ((3, 0) :: r)).length + s.length <= (encAL l s).length + 1 + 1 + 1 + r.length
    refine Nat.le_trans (tkL_enc l ((3, 0) :: r) s) ?_
    have e : (encAL l s).length + 1 + 1 + 1 + r.length = ((encAL l s).length + (r.length + 1)) + 2 := by lib_nat
    rw [e]; exact Nat.le_add_right _ _
  | .modG m l, r, s => by
    show (tkAL l ((4, m) :: r)).length + s.length <= (Found.Pnp760.unA m (encAL l s)).length + 1 + 1 + r.length
    rw [Found.Pnp2321.len_unA_eq]
    refine Nat.le_trans (tkL_enc l ((4, m) :: r) s) ?_
    have e : (encAL l s).length + m + 1 + 1 + 1 + r.length = ((encAL l s).length + (r.length + 1)) + (m + 2) := by lib_nat
    rw [e]; exact Nat.le_add_right _ _
theorem tkL_enc : forall (l : AFL) (r : List (Nat × Nat)) (s : List Bool),
    (tkAL l r).length + s.length <= (encAL l s).length + r.length
  | .nil, r, s => by
    show r.length + 1 + s.length <= s.length + 1 + r.length
    have e : s.length + 1 + r.length = r.length + 1 + s.length := by lib_nat
    rw [e]; exact Nat.le_refl _
  | .cons f l, r, s => by
    show (tkAL l (tkA f ((6, 0) :: r))).length + s.length <= (encA f (encAL l s)).length + 1 + r.length
    have h1 := tkL_enc l (tkA f ((6, 0) :: r)) s
    have h2 := tk_enc f ((6, 0) :: r) (encAL l s)
    refine Nat.le_trans h1 (Nat.le_trans (Nat.le_of_eq (Nat.add_comm _ _)) (Nat.le_trans h2 (Nat.le_of_eq ?_)))
    show (encA f (encAL l s)).length + (r.length + 1) = (encA f (encAL l s)).length + 1 + r.length
    exact (Nat.add_assoc _ _ _).symm.trans (Nat.add_right_comm _ _ _)
end

theorem tk_le_enc (f : AF) : (tkA f []).length <= (encA f []).length := tk_enc f [] []

end Found.Pnp3475

#print axioms Found.Pnp3475.dp_mz
#print axioms Found.Pnp3475.dpL_mz
#print axioms Found.Pnp3475.dp_enc
#print axioms Found.Pnp3475.var_ar
#print axioms Found.Pnp3475.tk_enc
#print axioms Found.Pnp3475.tkL_enc
#print axioms Found.Pnp3475.tk_le_enc
