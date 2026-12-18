/-
  T330 piece 1758. found/Pnp1758 -- the skeleton cells read by the checker on the honest layout (route
  (a)-2, PNP_MAP note 91 progress 407, completeness step H6z-11b): the checker reads the skeleton cells of
  register r at node u at cPos psK u r (Pnp1415) and the next s, W bits. With psK r = bin Lp (r B) this is
  r B + 2^Lp u (val_bin, len_bin of Pnp686), the place where the honest node layout holds the cells hv1,
  hv2, hv3 of register r (hon_six of Pnp1708, with ptr_at). So the three reads give the honest skeleton
  cells (sk_reads), the read hypotheses of sk_tab (Pnp1757).

  sk_reads.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1708
import found.Pnp1415

namespace Found.Pnp1758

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
open Found.Pnp1385 (bitsW)
open Found.Pnp1653 (putFs)
open Found.Pnp1654 (putAll)
open Found.Pnp1679 (Lay allC MemN DistN)
open Found.Pnp1681 (GapFrom)
open Found.Pnp686 (bin)
open Found.Pnp676 (p2)
open Found.Pnp1698 (nodeLay)
open Found.Pnp1700 (padV)
open Found.Pnp1702 (clmB)
open Found.Pnp1703 (skLo skHi)
open Found.Pnp1705 (cl0 cl1)
open Found.Pnp1708 (hv1 hv2 hv3 hv4 hv5 hv6 hon_six)

theorem sk_reads (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b s W V h : Nat) (c : Cfg)
    (xs : List (List Bool)) (k n W0 Q0 Lp B T r : Nat) (g : Nat -> Bool) (Vs : List Nat)
    (Fall : List (List Bool)) (u : Nat) (vpc vpd : Nat -> List Bool)
    (hs : forall q, q < n -> strAt xs k q =
      some (putAll (allC (p2 Lp) (nodeLay s W B T (hv1 mw xw p b s W c) (hv2 mw xw p b s W c) (hv3 mw xw p b s W c)
        (hv4 mw xw p b s V c) (hv5 mw xw p b s V c) (hv6 mw xw p b s h c) vpc vpd) Vs) (putFs Q0 W0 Fall g) q))
    (hd : DistN Vs) (hg : forall w, MemN w Vs -> GapFrom (p2 Lp) w 0 (nodeLay s W B T (hv1 mw xw p b s W c)
        (hv2 mw xw p b s W c) (hv3 mw xw p b s W c) (hv4 mw xw p b s V c) (hv5 mw xw p b s V c) (hv6 mw xw p b s h c) vpc vpd))
    (hu : u < pw 2 W) (hv : MemN u Vs) (hr : r < T) (ho : r * B + s + W + W + W + W < p2 Lp)
    (hsW : s <= W) (hV : V + 1 = W) (hh : h + h = W)
    (hlen : forall i, (nodeV mw xw p b (pw 2 s) c r i).length <= h)
    (hN : forall o, o < p2 Lp -> o + p2 Lp * u + W <= n) :
    rdL xs k (Found.Pnp1415.cPos (fun i => bin Lp (i * B)) u r) s [] = hv1 mw xw p b s W c r u /\
    rdL xs k (Found.Pnp1415.cPos (fun i => bin Lp (i * B)) u r + s) W [] = hv2 mw xw p b s W c r u /\
    rdL xs k (Found.Pnp1415.cPos (fun i => bin Lp (i * B)) u r + s + W) W [] = hv3 mw xw p b s W c r u := by
  have b0 : binV (bitsW W u) = u := Found.Pnp1385.binV_bitsW W _ hu
  have R := hon_six mw xw p b s W V h c xs k n W0 Q0 Lp B T r g Vs Fall (bitsW W u) vpc vpd hs hd hg
    (by rw [b0]; exact hv) hr ho hsW hV hh hlen (by rw [b0]; exact hN)
  obtain ⟨R1, R2, R3, _⟩ := R
  have o1 : r * B < p2 Lp := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (Nat.lt_of_le_of_lt (Nat.le_add_right _ _)
    (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) ho))))
  have o2 : r * B + s < p2 Lp := Nat.lt_of_le_of_lt (Nat.le_add_right _ _)
    (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) ho)))
  have o3 : r * B + s + W < p2 Lp := Nat.lt_of_le_of_lt (Nat.le_add_right _ _)
    (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) ho))
  rw [Found.Pnp1708.ptr_at Lp _ _ o1, b0] at R1
  rw [Found.Pnp1708.ptr_at Lp _ _ o2, b0] at R2
  rw [Found.Pnp1708.ptr_at Lp _ _ o3, b0] at R3
  have c0 : Found.Pnp1415.cPos (fun i => bin Lp (i * B)) u r = r * B + p2 Lp * u := by
    show Found.Pnp676.val (bin Lp (r * B)) + p2 (bin Lp (r * B)).length * u = _
    rw [Found.Pnp686.val_bin Lp _ o1, Found.Pnp686.len_bin]
  rw [c0]
  refine ⟨R1, ?_, ?_⟩
  · rw [Nat.add_right_comm]; exact R2
  · rw [Nat.add_right_comm (r * B) (p2 Lp * u) s, Nat.add_right_comm (r * B + s) (p2 Lp * u) W]; exact R3

end Found.Pnp1758

#print axioms Found.Pnp1758.sk_reads
