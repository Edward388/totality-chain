/-
  T330 piece 1715. found/Pnp1715 -- one honest item (route (a)-2, PNP_MAP note 91 progress 364,
  completeness step H6s-9): with the slot constants bin Lp of the honest node layout (pc at T B,
  predecessor at T B + W; per register K0, P1 = Hh = Q1, P2, C0 = Cl = psO, C1, Ps = psG), the honest
  record list recs (recs_honR, Pnp1707) and item fields, the honest readout fields, and the block
  simulation output equal to the true block output, the honest cell condition HonI (Pnp1650) of the item
  at position Q holds (hon_item_full): honI_item3 (Pnp1712) with HR from hr_of (Pnp1711) and HO from
  ho_of (Pnp1714). The pc, predecessor and end pc hypotheses stay as hypotheses here.

  hon_item_full.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1714

namespace Found.Pnp1715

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

theorem hon_item_full (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b s W V h : Nat) (c : Cfg)
    (xs : List (List Bool)) (k n W0 Q0 Lp B T : Nat) (g : Nat -> Bool) (Vs : List Nat)
    (Fall : List (List Bool)) (vpc vpd : Nat -> List Bool) (Q : Nat)
    (hs : forall q, q < n -> strAt xs k q =
      some (putAll (allC (p2 Lp) (nodeLay s W B T (hv1 mw xw p b s W c) (hv2 mw xw p b s W c) (hv3 mw xw p b s W c)
        (hv4 mw xw p b s V c) (hv5 mw xw p b s V c) (hv6 mw xw p b s h c) vpc vpd) Vs) (putFs Q0 W0 Fall g) q))
    (hd : DistN Vs) (hg : forall w, MemN w Vs -> GapFrom (p2 Lp) w 0 (nodeLay s W B T (hv1 mw xw p b s W c)
        (hv2 mw xw p b s W c) (hv3 mw xw p b s W c) (hv4 mw xw p b s V c) (hv5 mw xw p b s V c) (hv6 mw xw p b s h c) vpc vpd))
    (hv : MemN (binV (fN xs k Q W 0)) Vs) (ho : forall i, i < T -> i * B + s + W + W + W + W < p2 Lp)
    (hsW : s <= W) (hV : V + 1 = W) (hh : h + h = W)
    (hlen : forall r i, (nodeV mw xw p b (pw 2 s) c r i).length <= h)
    (hN : forall (u : List Bool) (o : Nat), MemN (binV u) Vs -> o < p2 Lp -> o + p2 Lp * binV u + W <= n)
    (h1 : 1 <= pw 2 s) (hsz : mw + b <= pw 2 s) (hS : pw 2 s < pw 2 W)
    (hB : forall r x, beta mw xw p b (pw 2 s) c r x < pw 2 (s + W)) (h0 : forall r, r < T -> c.regs r = [])
    (RG : Nat -> List Bool)
    (hR : forall r, r < T ->
      (St mw xw p b c (binV (fN xs k Q W 0) + 1)).regs r = RG r ++ bot (pw 2 s) ((St mw xw p b c (binV (fN xs k Q W 0))).regs r))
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
    (m2 : Nat) (b2 : Nat) (Pg : List IIns) (c2 : Cfg) (u : Nat) (hu : u + 1 < pw 2 W)
    (hj : fN xs k Q W 0 = bitsW W (u + 1))
    (hd' : rdL xs k (binV (rA (bin Lp (T * B + W)) (bitsW W (u + 1)))) W [] = bitsW W u)
    (hpc : rdL xs k (binV (rA (bin Lp (T * B)) (bitsW W u))) W [] = fN xs k (Q + 1 * W) W 0)
    (hle : binV (fN xs k (Q + 1 * W) W 0) <= Pg.length)
    (hE : binV (rdL xs k (binV (rA (bin Lp (T * B)) (fN xs k Q W 0))) W []) = Found.Pnp1304.mnL (irunW m2 xs Pg b2 c2).pc Pg.length)
    (hRG : forall r, r < T -> (irunW m2 xs Pg b2 c2).regs r = RG r) :
    HonI xs k s W T m2 b2 (bin Lp (T * B)) (bin Lp (T * B + W)) (fun i => bin Lp (i * B + s + W + W)) (fun i => bin Lp (i * B + s + W + W + W)) (fun i => bin Lp (i * B + s + W + W + W + W)) (fun i => bin Lp (i * B)) (fun i => bin Lp (i * B + s)) (fun i => bin Lp (i * B + s + W)) (fun i => bin Lp (i * B + s)) (fun i => bin Lp (i * B + s + W + W)) (fun i => bin Lp (i * B + s + W + W + W + W)) (fun i => bin Lp (i * B)) (fun i => bin Lp (i * B + s)) (fun i => bin Lp (i * B + s + W + W)) Pg Q c2 := by
  have HR := Found.Pnp1711.hr_of mw xw p b s W V h c xs k n W0 Q0 Lp B T g Vs Fall vpc vpd (fN xs k Q W 0) recs
    (itemP Q W) hs hd hg hv ho hsW hV hh hlen hN hcl1 hrec HF
  have HO := Found.Pnp1714.ho_of mw xw p b s W V h c xs k n W0 Q0 Lp B T g Vs Fall vpc vpd (fN xs k Q W 0) Q hs hd hg hv ho hsW
    hV hh hlen hN h1 hsz hS hB h0 (fun r hr => ⟨(hcl1 r hr).1, (hcl1 r hr).2.1⟩) RG hR HFo
  apply Found.Pnp1712.honI_item3 xs k s W T m2 b2 (bin Lp (T * B)) (bin Lp (T * B + W)) (fun i => bin Lp (i * B + s + W + W)) (fun i => bin Lp (i * B + s + W + W + W)) (fun i => bin Lp (i * B + s + W + W + W + W)) (fun i => bin Lp (i * B)) (fun i => bin Lp (i * B + s)) (fun i => bin Lp (i * B + s + W)) (fun i => bin Lp (i * B + s)) (fun i => bin Lp (i * B + s + W + W)) (fun i => bin Lp (i * B + s + W + W + W + W)) (fun i => bin Lp (i * B)) (fun i => bin Lp (i * B + s)) (fun i => bin Lp (i * B + s + W + W))
    Pg Q c2 u hu hj hd' hpc hle hE recs
    (fun i => hv4 mw xw p b s V c i (binV (fN xs k Q W 0))) (fun i => hv5 mw xw p b s V c i (binV (fN xs k Q W 0)))
    (fun i => sdec V (cl0 mw xw p b (pw 2 s) c (binV (fN xs k Q W 0)) i)) (fun i => sdec V (cl1 mw xw p b (pw 2 s) c (binV (fN xs k Q W 0)) i))
    (fun i => hv2 mw xw p b s W c i (cn (cl0 mw xw p b (pw 2 s) c (binV (fN xs k Q W 0)) i)))
    (fun i => hv2 mw xw p b s W c i (cn (cl1 mw xw p b (pw 2 s) c (binV (fN xs k Q W 0)) i)))
    (fun i => hv2 mw xw p b s W c i (binV (fN xs k Q W 0))) (fun i => hv1 mw xw p b s W c i (binV (fN xs k Q W 0))) (fun i => hv3 mw xw p b s W c i (binV (fN xs k Q W 0))) HR
    (fun r => bitsW W (kk mw xw p b s c r (binV (fN xs k Q W 0)))) (fun r => bitsW W (binV (hv1 mw xw p b s W c r (binV (fN xs k Q W 0)))))
  intro r hr
  obtain ⟨a0, a1, a2, a3, a4⟩ := HO r hr
  rw [hRG r hr]
  exact ⟨a0, a1, a2, a3, a4⟩

end Found.Pnp1715

#print axioms Found.Pnp1715.hon_item_full
