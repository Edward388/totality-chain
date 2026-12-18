/-
  T330 piece 1720. found/Pnp1720 -- one honest item from the true run (route (a)-2, PNP_MAP note 91
  progress 369, completeness step H6u): with the honest node layout whose pc and predecessor cells are
  hpcV (PCt) and hpdV (Pnp1717, Pnp1718), the item at node u + 1 of the IRM run on xw, checked on the
  checker's list xs that agrees with xw on string 0 when the program reads only string 0 (runW_agree,
  Pnp1719), with block number field bitsW W (u + 1) and start pc field bitsW W (PCt u), meets HonI
  (Pnp1650) with the block simulation configuration tops sz (St (u + 1)) (hon_item_true): hon_item_full
  (Pnp1715) with the block output blk_hR, blk_hRG (Pnp1716), the pc cells pc_cells and the end pc pct_end.

  hon_item_true.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1715
import found.Pnp1716
import found.Pnp1717
import found.Pnp1718
import found.Pnp1719

namespace Found.Pnp1720

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns strAt binV)
open Found.Pnp1179 (pw)
open Found.Pnp671 (bot)
open Found.Pnp1244 (St)
open Found.Pnp1249 (beta)
open Found.Pnp1251 (nodeV)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1317 (encC)
open Found.Pnp1318 (dropC)
open Found.Pnp1346 (okCP)
open Found.Pnp1350 (ownO)
open Found.Pnp1357 (fixC)
open Found.Pnp1359 (lstC)
open Found.Pnp1385 (bitsW)
open Found.Pnp1653 (putFs)
open Found.Pnp1654 (putAll)
open Found.Pnp1679 (Lay allC MemN DistN)
open Found.Pnp1681 (GapFrom)
open Found.Pnp686 (bin)
open Found.Pnp676 (p2)
open Found.Pnp1698 (nodeLay)
open Found.Pnp1700 (padV)
open Found.Pnp1705 (cl0)
open Found.Pnp1708 (hv1 hv2 hv3 hv4 hv5 hv6)
open Found.Pnp1709 (sdec cn)
open Found.Pnp1713 (kk)

open Found.Pnp1237 (irunW)
open Found.Pnp1430 (fN)
open Found.Pnp1437 (itemP)
open Found.Pnp1650 (HonI)
open Found.Pnp1653 (nthL)
open Found.Pnp1705 (cl1)

open Found.Pnp671 (tops)
open Found.Pnp1240 (blkS)
open Found.Pnp1717 (hpcV hpdV)
open Found.Pnp1718 (PCt)
open Found.Pnp1719 (RdBelow AgreeB)

theorem hon_item_true (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b s W V h : Nat) (c : Cfg)
    (xs : List (List Bool)) (k n W0 Q0 Lp B T : Nat) (g : Nat -> Bool) (Vs : List Nat)
    (Fall : List (List Bool)) (Q : Nat)
    (hs : forall q, q < n -> strAt xs k q =
      some (putAll (allC (p2 Lp) (nodeLay s W B T (hv1 mw xw p b s W c) (hv2 mw xw p b s W c) (hv3 mw xw p b s W c)
        (hv4 mw xw p b s V c) (hv5 mw xw p b s V c) (hv6 mw xw p b s h c) (hpcV W (PCt mw xw p b c)) (hpdV W)) Vs) (putFs Q0 W0 Fall g) q))
    (hd : DistN Vs) (hg : forall w, MemN w Vs -> GapFrom (p2 Lp) w 0 (nodeLay s W B T (hv1 mw xw p b s W c)
        (hv2 mw xw p b s W c) (hv3 mw xw p b s W c) (hv4 mw xw p b s V c) (hv5 mw xw p b s V c) (hv6 mw xw p b s h c) (hpcV W (PCt mw xw p b c)) (hpdV W)))
    (hv : MemN (binV (fN xs k Q W 0)) Vs) (ho : forall i, i < T -> i * B + s + W + W + W + W < p2 Lp)
    (hsW : s <= W) (hV : V + 1 = W) (hh : h + h = W)
    (hlen : forall r i, (nodeV mw xw p b (pw 2 s) c r i).length <= h)
    (hN : forall (u : List Bool) (o : Nat), MemN (binV u) Vs -> o < p2 Lp -> o + p2 Lp * binV u + W <= n)
    (h1 : 1 <= pw 2 s) (hsz : mw + b <= pw 2 s) (hS : pw 2 s < pw 2 W)
    (hB : forall r x, beta mw xw p b (pw 2 s) c r x < pw 2 (s + W)) (h0 : forall r, r < T -> c.regs r = [])
    (HFo : forall r, r < T ->
      rdL xs k (Q + (2 + 8 * T + 2 * r + 0) * W) W [] = bitsW W (kk mw xw p b s c r (binV (fN xs k Q W 0))) /\
      rdL xs k (Q + (2 + 8 * T + 2 * r + 1) * W) W [] = bitsW W (binV (hv1 mw xw p b s W c r (binV (fN xs k Q W 0)))))
    (hcl1 : forall i, i < T ->
      MemN (cn (cl0 mw xw p b (pw 2 s) c (binV (fN xs k Q W 0)) i)) Vs /\ cn (cl0 mw xw p b (pw 2 s) c (binV (fN xs k Q W 0)) i) < pw 2 V /\
      MemN (cn (cl1 mw xw p b (pw 2 s) c (binV (fN xs k Q W 0)) i)) Vs /\ cn (cl1 mw xw p b (pw 2 s) c (binV (fN xs k Q W 0)) i) < pw 2 V)
    (recs : List (List Bool)) (hrec : forall i, i < T -> Found.Pnp1676.RecOk (hv4 mw xw p b s V c i (binV (fN xs k Q W 0))) (hv5 mw xw p b s V c i (binV (fN xs k Q W 0)))
      (hv2 mw xw p b s W c i (cn (cl0 mw xw p b (pw 2 s) c (binV (fN xs k Q W 0)) i))) (hv2 mw xw p b s W c i (binV (fN xs k Q W 0)))
      (hv2 mw xw p b s W c i (cn (cl1 mw xw p b (pw 2 s) c (binV (fN xs k Q W 0)) i))) (hv1 mw xw p b s W c i (binV (fN xs k Q W 0)))
      (hv3 mw xw p b s W c i (binV (fN xs k Q W 0))) (fun j => nthL recs (8 * i + j)))
    (HF : forall i, i < T -> forall j, j < 8 -> fN xs k (itemP Q W + 8 * W * i) W j = nthL recs (8 * i + j))
    (hp1 : RdBelow p 1) (hag : AgreeB xs xw 1) (u : Nat) (hu : u + 1 < pw 2 W)
    (hj : fN xs k Q W 0 = bitsW W (u + 1)) (hv0 : MemN u Vs) (hoT : T * B + W < p2 Lp) (hpW : p.length < pw 2 W)
    (hpf : fN xs k (Q + 1 * W) W 0 = bitsW W (PCt mw xw p b c u)) :
    HonI xs k s W T mw b (bin Lp (T * B)) (bin Lp (T * B + W)) (fun i => bin Lp (i * B + s + W + W))
      (fun i => bin Lp (i * B + s + W + W + W)) (fun i => bin Lp (i * B + s + W + W + W + W)) (fun i => bin Lp (i * B))
      (fun i => bin Lp (i * B + s)) (fun i => bin Lp (i * B + s + W)) (fun i => bin Lp (i * B + s))
      (fun i => bin Lp (i * B + s + W + W)) (fun i => bin Lp (i * B + s + W + W + W + W)) (fun i => bin Lp (i * B))
      (fun i => bin Lp (i * B + s)) (fun i => bin Lp (i * B + s + W + W)) p Q
      (tops (pw 2 s) (St mw xw p b c (binV (fN xs k Q W 0)))) := by
  have b1 : binV (bitsW W (u + 1)) = u + 1 := Found.Pnp1385.binV_bitsW W _ hu
  have hm1 : MemN (u + 1) Vs := by rw [<- b1, <- hj]; exact hv
  obtain ⟨pd, pc0, pc1⟩ := Found.Pnp1717.pc_cells xs k n W0 Q0 Lp s W B T g Vs Fall (hv1 mw xw p b s W c)
    (hv2 mw xw p b s W c) (hv3 mw xw p b s W c) (hv4 mw xw p b s V c) (hv5 mw xw p b s V c) (hv6 mw xw p b s h c)
    (PCt mw xw p b c) u hs hd hg hu hv0 hm1 hoT hN
  have hrun := fun (cc : Cfg) => Found.Pnp1719.runW_agree mw xs xw p 1 hp1 ?_ b cc
  · apply Found.Pnp1715.hon_item_full mw xw p b s W V h c xs k n W0 Q0 Lp B T g Vs Fall
      (hpcV W (PCt mw xw p b c)) (hpdV W) Q hs hd hg hv ho hsW hV hh hlen hN h1 hsz hS hB h0
      (fun r => (blkS mw xw p b (pw 2 s) (St mw xw p b c (binV (fN xs k Q W 0)))).regs r)
      (fun r _ => Found.Pnp1716.blk_hR mw xw p b (pw 2 s) hsz c _ r) HFo hcl1 recs hrec HF
      mw b p (tops (pw 2 s) (St mw xw p b c (binV (fN xs k Q W 0)))) u hu hj pd
    · rw [pc0, hpf]
    · rw [hpf, Found.Pnp1385.binV_bitsW W _ (Nat.lt_of_le_of_lt (Found.Pnp1718.pct_le mw xw p b c u) hpW)]
      exact Found.Pnp1718.pct_le mw xw p b c u
    · rw [hj, pc1, hrun, Found.Pnp1718.pct_end mw xw p b (pw 2 s) W hsz c (u + 1) hpW, b1]
    · intro r _
      rw [hrun]
      exact Found.Pnp1716.blk_hRG mw xw p b (pw 2 s) c _ r
  · intro k' j hk
    exact hag k' j hk

end Found.Pnp1720

#print axioms Found.Pnp1720.hon_item_true
