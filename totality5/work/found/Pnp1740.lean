/-
  T330 piece 1740. found/Pnp1740 -- the honest value table (route (a)-2, PNP_MAP note 91 progress 389,
  completeness step H6z-3b-4): the checker reads the value lists of a predecessor from the value table,
  tvF at node u (Pnp1479): the own value cell of register r, decoded by decC. On the honest node layout
  this cell holds encC (padV h (nodeV r u)) (hv6, Pnp1708), so the table gives the padded true cell
  list of register r after block u (tvF_hon, through hon_six of Pnp1708 and dec_enc of Pnp1663).

  tvF_hon.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1708
import found.Pnp1479
import found.Pnp1663

namespace Found.Pnp1740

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

theorem tvF_hon (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b s W V h : Nat) (c : Cfg)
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
    Found.Pnp1479.tvF xs k W (fun i => bin Lp (i * B + s + W + W + W + W)) u r = padV h (nodeV mw xw p b (pw 2 s) c r u) := by
  have b0 : binV (bitsW W u) = u := Found.Pnp1385.binV_bitsW W _ hu
  have R := (hon_six mw xw p b s W V h c xs k n W0 Q0 Lp B T r g Vs Fall (bitsW W u) vpc vpd hs hd hg
    (by rw [b0]; exact hv) hr ho hsW hV hh hlen (by rw [b0]; exact hN)).2.2.2.2.2
  show Found.Pnp1338.decC (rdL xs k (binV (rA (bin Lp (r * B + s + W + W + W + W)) (bitsW W u))) W []) = _
  rw [R, b0]
  exact Found.Pnp1663.dec_enc _

end Found.Pnp1740

#print axioms Found.Pnp1740.tvF_hon
