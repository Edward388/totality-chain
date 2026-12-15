/-
  T330 piece 1537. found/Pnp1537 -- the arithmetic of the skeleton entry check (route (a)-2, PNP_MAP
  note 91 progress 170, step (c2-c)): the check is done on the table alone. For register r the own
  cell (j + 1, r) holds low1, hi1 (bottom bot1 = binV low1 + 2^s binV hi1, |low1| = s), and a passed
  strict readout makes the decoded own slot the node value outL, of length bot1 + |u| - segI(bot1) 2^s
  (u the register after the run). The checker counts that slot (Lown) and compares
  binV (zB s ++ hi1) + Lown with binV (low2 ++ hi2) + 2^s for the cell (j + 2, r). seg_hi: the segment
  of bot1 is binV hi1; sk_one: a passed compare gives the entry h1 of skH_skN (Pnp1494):
  binV low2 + 2^s binV hi2 + 2^s = bot1 + |u|.

  sub_succ', add_sub_le, pw_pos, len_zB, seg_hi, sk_one.
    * seg_hi, sk_one.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1374
import found.Pnp1373
import found.Pnp1234
import found.Pnp713

namespace Found.Pnp1537

open Found.Pnp774 (binV)
open Found.Pnp1179 (pw)
open Found.Pnp707 (segI)
open Found.Pnp1352 (zB)

theorem sub_succ' (c : Nat) : forall a : Nat, (c + 1) - (a + 1) = c - a
  | 0 => rfl
  | a + 1 => congrArg Nat.pred (sub_succ' c a)

/-- Adding back a difference. -/
theorem add_sub_le : forall (a c : Nat), a <= c -> a + (c - a) = c
  | 0, c, _ => by rw [Nat.zero_add]; rfl
  | a + 1, 0, h => nomatch h
  | a + 1, c + 1, h => by
    have e : (c + 1) - (a + 1) = c - a := sub_succ' c a
    rw [e, Nat.add_assoc, Nat.add_comm 1 (c - a), <- Nat.add_assoc, add_sub_le a c (Nat.le_of_succ_le_succ h)]

theorem pw_pos : forall s : Nat, 1 <= pw 2 s
  | 0 => Nat.le_refl 1
  | s + 1 => Nat.le_trans (pw_pos s) (Nat.le_trans (Nat.le_add_right (pw 2 s) (pw 2 s))
      (Nat.le_of_eq (Nat.two_mul (pw 2 s)).symm))

theorem len_zB : forall s : Nat, (zB s).length = s
  | 0 => rfl
  | s + 1 => congrArg Nat.succ (len_zB s)

/-- The segment of a bottom made of a low chunk of width s and a high chunk. -/
theorem seg_hi (lo hi : List Bool) (s : Nat) (hl : lo.length = s) :
    segI (pw 2 s) (binV lo + pw 2 s * binV hi) = binV hi := by
  have lt : binV lo < pw 2 s := by
    have t := Found.Pnp1373.binV_lt lo
    rw [hl] at t
    exact t
  apply Found.Pnp713.segI_eq (pw 2 s) (pw_pos s)
  · rw [Nat.mul_comm (binV hi) (pw 2 s)]
    exact Nat.le_add_left _ _
  · rw [Nat.mul_comm (binV hi) (pw 2 s), Nat.add_comm (pw 2 s * binV hi) (pw 2 s)]
    exact Nat.add_lt_add_right lt _

/-- The skeleton entry check of one register gives the entry h1. -/
theorem sk_one (s U Lown : Nat) (lo1 hi1 lo2 hi2 : List Bool) (hl1 : lo1.length = s) (hl2 : lo2.length = s)
    (hown : Lown = (binV lo1 + pw 2 s * binV hi1) + U - segI (pw 2 s) (binV lo1 + pw 2 s * binV hi1) * pw 2 s)
    (hchk : binV (zB s ++ hi1) + Lown = binV (lo2 ++ hi2) + pw 2 s) :
    binV lo2 + pw 2 s * binV hi2 + pw 2 s = binV lo1 + pw 2 s * binV hi1 + U := by
  rw [Found.Pnp1234.binV_app, Found.Pnp1234.binV_app, Found.Pnp1374.binV_zB, len_zB, hl2, Nat.zero_add] at hchk
  rw [seg_hi lo1 hi1 s hl1, Nat.mul_comm (binV hi1) (pw 2 s)] at hown
  have le : pw 2 s * binV hi1 <= binV lo1 + pw 2 s * binV hi1 + U :=
    Nat.le_trans (Nat.le_add_left _ (binV lo1)) (Nat.le_add_right _ U)
  rw [<- hchk, hown]
  exact add_sub_le _ _ le

end Found.Pnp1537

#print axioms Found.Pnp1537.sub_succ'
#print axioms Found.Pnp1537.add_sub_le
#print axioms Found.Pnp1537.pw_pos
#print axioms Found.Pnp1537.len_zB
#print axioms Found.Pnp1537.seg_hi
#print axioms Found.Pnp1537.sk_one
