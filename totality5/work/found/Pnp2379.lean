/-
  T330 piece 2379. found/Pnp2379 -- three alignment facts for window 4's NOF bound (cell 3, ACC0 formulas; answer
  to window 4, 2026-12-20 20:13).

  lib/acc/AccNofInAccD (window 4) asks for szA f + lvA f + fanA f <= c enc f, the moduli bound in the form ModLe
  (lib/acc/AccModelTr) and the three equations of the assignment asg (Pnp191). lv_enc: the number of variable
  leaves lvA (lib/acc/AccRestrict) is at most the code length (each leaf takes at least one bit of the code), so
  szA f + lvA f + fanA f <= 3 |encA f []| (with Pnp2374). modle_of: window 5's modLe (Pnp827) gives ModLe. asg_nil,
  asg_zero, asg_succ: the three equations, by rfl.
    * lv_enc_r, lvL_enc_r, lv_enc, sz_lv_fan_enc, modle_of, modleL_of, asg_nil, asg_zero, asg_succ.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2374
import found.Pnp827
import lib.acc.AccRestrict
import lib.acc.AccModelTr

namespace Found.Pnp2379

set_option autoImplicit false

open Found.Pnp815 (AF AFL szA)
open Found.Pnp821 (encA encAL)
open Found.Pnp2321 (len_unA_eq)

mutual
theorem lv_enc_r : forall (f : AF) (r : List Bool), r.length + LibAccRestrict.lvA f <= (encA f r).length
  | .var i, r => by
    show r.length + 1 <= (Found.Pnp760.unA i r).length + 1 + 1
    rw [len_unA_eq]
    exact Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.succ_le_succ (Nat.le_add_right _ _)))
  | .neg f, r => Nat.le_succ_of_le (Nat.le_succ_of_le (lv_enc_r f r))
  | .andG l, r => Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ_of_le (lvL_enc_r l r)))
  | .orG l, r => Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ_of_le (lvL_enc_r l r)))
  | .modG m l, r => by
    show r.length + LibAccRestrict.lvL l <= (Found.Pnp760.unA m (encAL l r)).length + 1 + 1
    rw [len_unA_eq]
    exact Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_trans (lvL_enc_r l r) (Nat.le_succ_of_le (Nat.le_add_right _ _))))
theorem lvL_enc_r : forall (l : AFL) (r : List Bool), r.length + LibAccRestrict.lvL l <= (encAL l r).length
  | .nil, r => Nat.le_succ r.length
  | .cons f l, r => by
    show r.length + (LibAccRestrict.lvA f + LibAccRestrict.lvL l) <= (encA f (encAL l r)).length + 1
    have e : r.length + (LibAccRestrict.lvA f + LibAccRestrict.lvL l) =
        r.length + LibAccRestrict.lvL l + LibAccRestrict.lvA f := by
      rw [Nat.add_comm (LibAccRestrict.lvA f), Nat.add_assoc]
    rw [e]
    exact Nat.le_succ_of_le (Nat.le_trans (Nat.add_le_add_right (lvL_enc_r l r) _) (lv_enc_r f (encAL l r)))
end

theorem lv_enc (f : AF) : LibAccRestrict.lvA f <= (encA f []).length :=
  Nat.le_trans (Nat.le_of_eq (Nat.zero_add _).symm) (lv_enc_r f [])

theorem sz_lv_fan_enc (f : AF) :
    szA f + LibAccRestrict.lvA f + LibAccToLCShape.fanA f <= 3 * (encA f []).length := by
  have e : 3 * (encA f []).length = (encA f []).length + 2 * (encA f []).length := by
    rw [Nat.succ_mul]
    exact Nat.add_comm _ _
  rw [e, Nat.add_assoc, Nat.add_comm (LibAccRestrict.lvA f), ← Nat.add_assoc]
  have h := Found.Pnp2374.sz_fan_enc f
  rw [Nat.add_comm (szA f + LibAccToLCShape.fanA f)]
  exact Nat.add_le_add (lv_enc f) h

mutual
theorem modle_of (M : Nat) : forall f : AF, Found.Pnp827.modLe M f -> LibAccModelTr.ModLe M f
  | .var _, _ => True.intro
  | .neg f, h => modle_of M f h
  | .andG l, h => modleL_of M l h
  | .orG l, h => modleL_of M l h
  | .modG _ l, h => And.intro h.1 (modleL_of M l h.2)
theorem modleL_of (M : Nat) : forall l : AFL, Found.Pnp827.modLeL M l -> LibAccModelTr.ModLeL M l
  | .nil, _ => True.intro
  | .cons f l, h => And.intro (modle_of M f h.1) (modleL_of M l h.2)
end

theorem asg_nil (i : Nat) : Found.Pnp191.asg [] i = false := rfl
theorem asg_zero (b : Bool) (x : List Bool) : Found.Pnp191.asg (b :: x) 0 = b := rfl
theorem asg_succ (b : Bool) (x : List Bool) (i : Nat) : Found.Pnp191.asg (b :: x) (i + 1) = Found.Pnp191.asg x i := rfl

end Found.Pnp2379
#print axioms Found.Pnp2379.lv_enc_r
#print axioms Found.Pnp2379.lvL_enc_r
#print axioms Found.Pnp2379.lv_enc
#print axioms Found.Pnp2379.sz_lv_fan_enc
#print axioms Found.Pnp2379.modle_of
#print axioms Found.Pnp2379.modleL_of
#print axioms Found.Pnp2379.asg_nil
#print axioms Found.Pnp2379.asg_zero
#print axioms Found.Pnp2379.asg_succ
