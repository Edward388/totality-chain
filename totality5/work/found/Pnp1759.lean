/-
  T330 piece 1759. found/Pnp1759 -- the checker's skeleton is the true skeleton on the honest string
  (route (a)-2, PNP_MAP note 91 progress 408, completeness step H6z-11c): on the honest node layout with
  every node u <= j laid out, the skeleton cells of every register below K <= T read as the honest cells
  (sk_reads, Pnp1758), so the checker's skeleton of every block u <= j is the true skeleton skT
  (sk_tab, Pnp1757), when the window starts are below 2^(s + W) and the top lengths below 2^W (sk_hon).
  This is the skeleton hypothesis hsk of item_eqvT (Pnp1756).

  sk_hon.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1758
import found.Pnp1757

namespace Found.Pnp1759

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

theorem sk_hon (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b s W V h : Nat) (c : Cfg)
    (xs : List (List Bool)) (k n W0 Q0 Lp B T K j : Nat) (g : Nat -> Bool) (Vs : List Nat)
    (Fall : List (List Bool)) (vpc vpd : Nat -> List Bool)
    (hs : forall q, q < n -> strAt xs k q =
      some (putAll (allC (p2 Lp) (nodeLay s W B T (hv1 mw xw p b s W c) (hv2 mw xw p b s W c) (hv3 mw xw p b s W c)
        (hv4 mw xw p b s V c) (hv5 mw xw p b s V c) (hv6 mw xw p b s h c) vpc vpd) Vs) (putFs Q0 W0 Fall g) q))
    (hd : DistN Vs) (hg : forall w, MemN w Vs -> GapFrom (p2 Lp) w 0 (nodeLay s W B T (hv1 mw xw p b s W c)
        (hv2 mw xw p b s W c) (hv3 mw xw p b s W c) (hv4 mw xw p b s V c) (hv5 mw xw p b s V c) (hv6 mw xw p b s h c) vpc vpd))
    (hu : forall u, u <= j -> u < pw 2 W) (hv : forall u, u <= j -> MemN u Vs) (hK : K <= T)
    (ho : forall r, r < K -> r * B + s + W + W + W + W < p2 Lp)
    (hsW : s <= W) (hV : V + 1 = W) (hh : h + h = W)
    (hlen : forall r i, (nodeV mw xw p b (pw 2 s) c r i).length <= h)
    (hN : forall u, u <= j -> forall o, o < p2 Lp -> o + p2 Lp * u + W <= n)
    (hlo : forall u, u <= j -> forall r, r < K -> beta mw xw p b (pw 2 s) c r u < pw 2 (s + W))
    (htp : forall u, u <= j -> forall r, r < K -> (Found.Pnp671.top (pw 2 s) ((St mw xw p b c u).regs r)).length < pw 2 W) :
    forall u, u <= j ->
      Found.Pnp1387.skH s K (Found.Pnp1415.tbT xs k (fun i => bin Lp (i * B)) s W W) u =
        Found.Pnp1254.skT mw xw p b (pw 2 s) c K u := by
  intro u hj
  have R := fun r (hr : r < K) => Found.Pnp1758.sk_reads mw xw p b s W V h c xs k n W0 Q0 Lp B T r g Vs Fall u vpc vpd
    hs hd hg (hu u hj) (hv u hj) (Nat.lt_of_lt_of_le hr hK) (ho r hr) hsW hV hh (hlen r) (hN u hj)
  exact Found.Pnp1757.sk_tab mw xw p b s W K c xs k (fun i => bin Lp (i * B)) u
    (fun r hr => (R r hr).1) (fun r hr => (R r hr).2.1) (fun r hr => (R r hr).2.2) (hlo u hj) (htp u hj)

end Found.Pnp1759

#print axioms Found.Pnp1759.sk_hon
