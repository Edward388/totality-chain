/-
  T330 piece 1316. found/Pnp1316 -- segments of a power-of-two size (route (a)-2, step (viii),
  PNP_MAP note 91 progress 44, part (c3): the skeleton and cell reads use segI sz i, the segment of
  position i, and the offset i - segI sz i * sz. The size sz only has lower bounds (mw + b <= sz,
  1 <= sz), so the checker takes sz = 2^e. Then for a position stored least significant bit first the
  segment is the register with its e low bits dropped and the offset is those e bits: binV l =
  binV (dp e l) * 2^e + binV (tk e l) with binV (tk e l) < 2^e (split, tk_lt), so
  segI (2^e) (binV l) = binV (dp e l) (seg_dp) and the offset is binV (tk e l) (off_tk). No division
  or multiplication gadget is needed: dropping e bits is e pops).

  pw_pos, e_split, split, e_lt, tk_lt, seg_dp, add_sub_l, off_tk.
    * seg_dp, off_tk.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1315
import found.Pnp713
import found.Pnp1234

namespace Found.Pnp1316

open Found.Pnp774 (binV)
open Found.Pnp1234 (tk dp)
open Found.Pnp707 (segI)
open Found.Pnp1179 (pw)

theorem pw_pos (e : Nat) : 0 < pw 2 e := Found.Pnp1179.pw_pos 2 (Nat.le_succ 1) e

theorem e_split (V D P T c : Nat) (h : V = D * P + T) : 2 * V + c = D * (2 * P) + (2 * T + c) := by
  rw [h]; lib_nat

theorem split : forall (e : Nat) (l : List Bool),
    binV l = binV (dp e l) * pw 2 e + binV (tk e l)
  | 0, l => (Nat.mul_one (binV l)).symm
  | e + 1, [] => (Nat.zero_mul (pw 2 (e + 1))).symm
  | e + 1, false :: l => e_split (binV l) (binV (dp e l)) (pw 2 e) (binV (tk e l)) 0 (split e l)
  | e + 1, true :: l => e_split (binV l) (binV (dp e l)) (pw 2 e) (binV (tk e l)) 1 (split e l)

theorem e_lt (T P c : Nat) (h : T < P) (hc : c <= 1) : 2 * T + c < 2 * P := by
  have e : 2 * T + 1 + 1 = 2 * (T + 1) := by lib_nat
  have h2 : 2 * T + 1 + 1 <= 2 * P := by rw [e]; exact Nat.mul_le_mul_left 2 h
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_left hc _) (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h2)

theorem tk_lt : forall (e : Nat) (l : List Bool), binV (tk e l) < pw 2 e
  | 0, _ => Nat.zero_lt_succ 0
  | e + 1, [] => pw_pos (e + 1)
  | e + 1, false :: l => e_lt _ _ 0 (tk_lt e l) (Nat.zero_le 1)
  | e + 1, true :: l => e_lt _ _ 1 (tk_lt e l) (Nat.le_refl 1)

/-- The segment of a binary position, for segments of size 2^e. -/
theorem seg_dp (e : Nat) (l : List Bool) : segI (pw 2 e) (binV l) = binV (dp e l) := by
  have hs := split e l
  apply Found.Pnp713.segI_eq _ (pw_pos e)
  · rw [hs]; exact Nat.le_add_right _ _
  · rw [hs]; exact Nat.add_lt_add_left (tk_lt e l) _

theorem add_sub_l : forall (n m : Nat), n + m - n = m
  | 0, m => Nat.zero_add m
  | n + 1, m => by
    show Nat.pred ((n + 1 + m) - n) = m
    rw [Nat.add_right_comm n 1 m]
    show Nat.pred ((n + (m + 1)) - n) = m
    rw [add_sub_l n (m + 1)]
    rfl

/-- The offset inside the segment is the e low bits. -/
theorem off_tk (e : Nat) (l : List Bool) :
    binV l - segI (pw 2 e) (binV l) * pw 2 e = binV (tk e l) := by
  rw [seg_dp, split e l, add_sub_l]

end Found.Pnp1316

#print axioms Found.Pnp1316.pw_pos
#print axioms Found.Pnp1316.e_split
#print axioms Found.Pnp1316.split
#print axioms Found.Pnp1316.e_lt
#print axioms Found.Pnp1316.tk_lt
#print axioms Found.Pnp1316.seg_dp
#print axioms Found.Pnp1316.add_sub_l
#print axioms Found.Pnp1316.off_tk
