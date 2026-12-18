/-
  T330 piece 1710. found/Pnp1710 -- the window length cell is at most a segment (route (a)-2, PNP_MAP
  note 91 progress 359, completeness step H6s-7k): a - b <= z from a <= b + z (sub_le_add, by
  structural recursion, no truncated-subtraction library lemma). The honest window length cell hv3
  (Pnp1708) holds |regs| - beta with |regs| <= beta + 2^s (bot_add, Pnp1668), so its value is at most
  2^s when 2^s < 2^W (win_hL): the hypothesis hL of recs_honR (Pnp1707).

  sub_le_add, win_hL.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1708
import found.Pnp1709
import found.Pnp1707
import found.Pnp1690
import found.Pnp1668

namespace Found.Pnp1710

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns strAt binV)
open Found.Pnp1179 (pw)
open Found.Pnp1244 (St)
open Found.Pnp1249 (beta)
open Found.Pnp1251 (nodeV)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1317 (encC)
open Found.Pnp1357 (fixC)
open Found.Pnp1385 (bitsW)
open Found.Pnp1653 (putFs nthL)
open Found.Pnp1654 (putAll)
open Found.Pnp1679 (Lay allC MemN DistN)
open Found.Pnp1681 (GapFrom)
open Found.Pnp686 (bin)
open Found.Pnp676 (p2)
open Found.Pnp1698 (nodeLay)
open Found.Pnp1700 (padV)
open Found.Pnp1705 (cl0 cl1)
open Found.Pnp1708 (hv1 hv2 hv3 hv4 hv5 hv6)
open Found.Pnp1709 (sdec cn)

theorem sub_le_add : forall (a b z : Nat), a <= b + z -> a - b <= z
  | a, 0, z, h => by rw [Nat.sub_zero]; rw [Nat.zero_add] at h; exact h
  | 0, b + 1, z, _ => by rw [Nat.zero_sub]; exact Nat.zero_le _
  | a + 1, b + 1, z, h => by
    rw [Nat.succ_sub_succ]
    apply sub_le_add a b z
    have e : b + 1 + z = (b + z) + 1 := Nat.add_right_comm b 1 z
    rw [e] at h; exact Nat.le_of_succ_le_succ h

theorem win_hL (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b s W : Nat) (c : Cfg) (r v : Nat)
    (hS : pw 2 s < pw 2 W) : binV (hv3 mw xw p b s W c r v) <= pw 2 s := by
  have q : ((St mw xw p b c v).regs r).length - beta mw xw p b (pw 2 s) c r v <= pw 2 s :=
    sub_le_add _ _ _ (Found.Pnp1668.bot_add _ _)
  show binV (bitsW W _) <= pw 2 s
  rw [Found.Pnp1385.binV_bitsW W _ (Nat.lt_of_le_of_lt q hS)]
  exact q

end Found.Pnp1710

#print axioms Found.Pnp1710.sub_le_add
#print axioms Found.Pnp1710.win_hL
