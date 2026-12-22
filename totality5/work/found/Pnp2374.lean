/-
  T330 piece 2374. found/Pnp2374 -- the size and the fan-in of a formula are bounded by its code length (cell 3,
  ACC0 formulas; answer to window 4, 2026-12-20 19:54).

  The gate count szA (Pnp815) and the largest fan-in fanA (lib/acc/AccToLCShape) are each at most the nesting
  measure mz (Pnp821), which is at most the code length (Pnp2321.encA_ge). So szA f + fanA f <= 2 |encA f []|: a
  formula family whose codes are short has size and fan-in bounded by the same polynomial, which is what the
  conversion lib/acc/AccConvModel.conv_model asks for.
    * sz_mz, szL_mz, len_mz, fan_mz, fanL_mz, mz_enc, sz_fan_enc.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2321
import found.Pnp379
import lib.acc.AccToLCShape

namespace Found.Pnp2374

set_option autoImplicit false

open Found.Pnp815 (AF AFL szA szL)
open Found.Pnp821 (encA mz mzL)
open LibAccToLCShape (fanA fanL lenL)
open Found.Pnp379 (max_le')

mutual
theorem sz_mz : forall f : AF, szA f <= mz f
  | .var _ => Nat.le_refl 0
  | .neg f => Nat.succ_le_succ (sz_mz f)
  | .andG l => Nat.succ_le_succ (szL_mz l)
  | .orG l => Nat.succ_le_succ (szL_mz l)
  | .modG _ l => Nat.succ_le_succ (szL_mz l)
theorem szL_mz : forall l : AFL, szL l <= mzL l
  | .nil => Nat.le_refl 0
  | .cons f l => Nat.le_succ_of_le (Nat.add_le_add (sz_mz f) (szL_mz l))
end

theorem len_mz : forall l : AFL, lenL l <= mzL l
  | .nil => Nat.le_refl 0
  | .cons _ l => Nat.succ_le_succ (Nat.le_trans (len_mz l) (Nat.le_add_left _ _))

mutual
theorem fan_mz : forall f : AF, fanA f <= mz f
  | .var _ => Nat.le_refl 0
  | .neg f => Nat.le_succ_of_le (fan_mz f)
  | .andG l => max_le' _ _ _ (Nat.le_succ_of_le (len_mz l)) (Nat.le_succ_of_le (fanL_mz l))
  | .orG l => max_le' _ _ _ (Nat.le_succ_of_le (len_mz l)) (Nat.le_succ_of_le (fanL_mz l))
  | .modG _ l => max_le' _ _ _ (Nat.le_succ_of_le (len_mz l)) (Nat.le_succ_of_le (fanL_mz l))
theorem fanL_mz : forall l : AFL, fanL l <= mzL l
  | .nil => Nat.le_refl 0
  | .cons f l => max_le' _ _ _ (Nat.le_succ_of_le (Nat.le_trans (fan_mz f) (Nat.le_add_right _ _)))
      (Nat.le_succ_of_le (Nat.le_trans (fanL_mz l) (Nat.le_add_left _ _)))
end

theorem mz_enc (f : AF) : mz f <= (encA f []).length :=
  Nat.le_trans (Nat.le_trans (Nat.le_add_left (mz f) 0) (Nat.le_add_right _ _)) (Found.Pnp2321.encA_ge f [])

theorem sz_fan_enc (f : AF) : szA f + fanA f <= 2 * (encA f []).length := by
  have e : 2 * (encA f []).length = (encA f []).length + (encA f []).length := Nat.two_mul _
  rw [e]
  exact Nat.add_le_add (Nat.le_trans (sz_mz f) (mz_enc f)) (Nat.le_trans (fan_mz f) (mz_enc f))

end Found.Pnp2374
#print axioms Found.Pnp2374.sz_mz
#print axioms Found.Pnp2374.szL_mz
#print axioms Found.Pnp2374.len_mz
#print axioms Found.Pnp2374.fan_mz
#print axioms Found.Pnp2374.fanL_mz
#print axioms Found.Pnp2374.mz_enc
#print axioms Found.Pnp2374.sz_fan_enc
