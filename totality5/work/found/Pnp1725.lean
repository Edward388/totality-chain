/-
  T330 piece 1725. found/Pnp1725 -- every honest item meets HonI (route (a)-2, PNP_MAP note 91 progress
  374, completeness step H6v-5): for a list l of predecessor nodes there is one item list Fs (ex_items,
  Pnp1723, with the honest item field lists of item_ex, Pnp1724) such that in every honest string whose
  field area is pre0 ++ Fs at Q0 (fields of width W) over the honest node layout, every node u + 1 with
  u in l has an item at some Q whose block number field is bitsW W (u + 1) and which meets HonI (Pnp1650)
  with the block simulation configuration tops sz (St (u + 1)) (hon_all): the fields read back by
  it_reads (Pnp1721) give the hypotheses hj, hpf, HF, HFo of hon_item_true (Pnp1720).

  SlH, hon_all.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1724

namespace Found.Pnp1725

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

open Found.Pnp1653 (AllW)
open Found.Pnp1721 (itF roL)
open Found.Pnp1724 (ItemOk)

/-- The honest node layout. -/
def SlH (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b s W V h B T : Nat) (c : Cfg) : Lay :=
  nodeLay s W B T (hv1 mw xw p b s W c) (hv2 mw xw p b s W c) (hv3 mw xw p b s W c)
    (hv4 mw xw p b s V c) (hv5 mw xw p b s V c) (hv6 mw xw p b s h c) (hpcV W (PCt mw xw p b c)) (hpdV W)

theorem hon_all (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b s W V h B T Lp : Nat) (c : Cfg)
    (l : List Nat) (pre0 : List (List Bool))
    (hb : b <= pw 2 s) (h1 : 1 <= pw 2 s) (hW : s + 2 <= W) (hS : pw 2 s < pw 2 W)
    (hB : forall i v, beta mw xw p b (pw 2 s) c i v < pw 2 (s + W)) :
    Exists fun Fs : List (List Bool) => Fs.length = l.length * (2 + (8 * T + 2 * T)) /\ AllW W Fs /\
    forall (xs : List (List Bool)) (k n Q0 : Nat) (g : Nat -> Bool) (Vs : List Nat),
    (forall q, q < n -> strAt xs k q =
      some (putAll (allC (p2 Lp) (SlH mw xw p b s W V h B T c) Vs) (putFs Q0 W (pre0 ++ Fs) g) q)) ->
    DistN Vs -> (forall w, MemN w Vs -> GapFrom (p2 Lp) w 0 (SlH mw xw p b s W V h B T c)) ->
    (forall w, MemN w Vs -> p2 Lp * (w + 1) <= Q0) -> AllW W pre0 ->
    Q0 + (pre0.length + l.length * (2 + (8 * T + 2 * T))) * W <= n ->
    (forall i, i < T -> i * B + s + W + W + W + W < p2 Lp) -> V + 1 = W -> h + h = W ->
    (forall r i, (nodeV mw xw p b (pw 2 s) c r i).length <= h) ->
    (forall (u : List Bool) (o : Nat), MemN (binV u) Vs -> o < p2 Lp -> o + p2 Lp * binV u + W <= n) ->
    mw + b <= pw 2 s -> (forall r, r < T -> c.regs r = []) ->
    RdBelow p 1 -> AgreeB xs xw 1 -> T * B + W < p2 Lp -> p.length < pw 2 W ->
    forall u, MemN u l -> u + 1 < pw 2 W -> MemN u Vs -> MemN (u + 1) Vs ->
    (forall i, i < T ->
      MemN (cn (cl0 mw xw p b (pw 2 s) c (u + 1) i)) Vs /\ cn (cl0 mw xw p b (pw 2 s) c (u + 1) i) < pw 2 V /\
      MemN (cn (cl1 mw xw p b (pw 2 s) c (u + 1) i)) Vs /\ cn (cl1 mw xw p b (pw 2 s) c (u + 1) i) < pw 2 V) ->
    Exists fun Q : Nat => fN xs k Q W 0 = bitsW W (u + 1) /\
    HonI xs k s W T mw b (bin Lp (T * B)) (bin Lp (T * B + W)) (fun i => bin Lp (i * B + s + W + W))
      (fun i => bin Lp (i * B + s + W + W + W)) (fun i => bin Lp (i * B + s + W + W + W + W)) (fun i => bin Lp (i * B))
      (fun i => bin Lp (i * B + s)) (fun i => bin Lp (i * B + s + W)) (fun i => bin Lp (i * B + s))
      (fun i => bin Lp (i * B + s + W + W)) (fun i => bin Lp (i * B + s + W + W + W + W)) (fun i => bin Lp (i * B))
      (fun i => bin Lp (i * B + s)) (fun i => bin Lp (i * B + s + W + W)) p Q
      (tops (pw 2 s) (St mw xw p b c (u + 1))) := by
  obtain ⟨Fs, lF, wF, pF⟩ := Found.Pnp1723.ex_items W (2 + (8 * T + 2 * T)) (ItemOk mw xw p b s W V T c) l
    (fun u _ => Found.Pnp1724.item_ex mw xw p b s W V T c u hb h1 hW hS hB)
  refine ⟨Fs, lF, wF, ?_⟩
  intro xs k n Q0 g Vs hs hd hg hq w0 hn ho hV hh hlen hN hsz h0 hp1 hag hoT hpW u hul hu hv0 hm1 hcl
  obtain ⟨pre, Fv, rest, i, eF, lp, lv, ⟨recs, eV, lr, okr⟩⟩ := pF u hul
  have eA : pre0 ++ Fs = (pre0 ++ pre) ++ (itF (bitsW W (u + 1)) (bitsW W (PCt mw xw p b c u)) recs
      (roL (fun r => bitsW W (kk mw xw p b s c r (u + 1))) (fun r => bitsW W (binV (hv1 mw xw p b s W c r (u + 1)))) T) ++ rest) := by
    rw [eF, <- eV, Found.Pnp1722.app_assoc']
  have hs2 : forall q, q < n -> strAt xs k q = some (putAll (allC (p2 Lp) (SlH mw xw p b s W V h B T c) Vs)
      (putFs Q0 W ((pre0 ++ pre) ++ (itF (bitsW W (u + 1)) (bitsW W (PCt mw xw p b c u)) recs
      (roL (fun r => bitsW W (kk mw xw p b s c r (u + 1))) (fun r => bitsW W (binV (hv1 mw xw p b s W c r (u + 1)))) T) ++ rest)) g) q) := by
    intro q hq'; rw [<- eA]; exact hs q hq'
  have wA : AllW W ((pre0 ++ pre) ++ (itF (bitsW W (u + 1)) (bitsW W (PCt mw xw p b c u)) recs
      (roL (fun r => bitsW W (kk mw xw p b s c r (u + 1))) (fun r => bitsW W (binV (hv1 mw xw p b s W c r (u + 1)))) T) ++ rest)) := by
    rw [<- eA]; exact Found.Pnp1674.allW_app W _ _ w0 wF
  have nA : Q0 + ((pre0 ++ pre).length + (2 + (8 * T + 2 * T))) * W <= n := by
    have lFs : Fs.length = pre.length + (2 + (8 * T + 2 * T)) + rest.length := by
      rw [eF, Found.Pnp1674.len_appL, Found.Pnp1674.len_appL, lv]; exact (Nat.add_assoc _ _ _).symm
    have le1 : pre.length + (2 + (8 * T + 2 * T)) <= l.length * (2 + (8 * T + 2 * T)) := by
      rw [<- lF, lFs]; exact Nat.le_add_right _ _
    rw [Found.Pnp1674.len_appL, Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right W (Nat.add_le_add_left le1 _)) Q0) hn
  obtain ⟨rj, rpc, rHF, rHFo⟩ := Found.Pnp1721.it_reads xs k n W (p2 Lp) Q0 g (SlH mw xw p b s W V h B T c) Vs
    (pre0 ++ pre) rest recs (bitsW W (u + 1)) (bitsW W (PCt mw xw p b c u))
    (fun r => bitsW W (kk mw xw p b s c r (u + 1))) (fun r => bitsW W (binV (hv1 mw xw p b s W c r (u + 1)))) T
    hs2 hg hq wA lr nA
  have e : binV (fN xs k (Q0 + (pre0 ++ pre).length * W) W 0) = u + 1 := by
    rw [rj]; exact Found.Pnp1385.binV_bitsW W _ hu
  have H := Found.Pnp1720.hon_item_true mw xw p b s W V h c xs k n W Q0 Lp B T g Vs (pre0 ++ Fs)
    (Q0 + (pre0 ++ pre).length * W) hs hd hg (by rw [e]; exact hm1) ho (Nat.le_trans (Nat.le_add_right s 2) hW)
    hV hh hlen hN h1 hsz hS hB h0 (by rw [e]; exact rHFo) (by rw [e]; exact hcl) recs (by rw [e]; exact okr) rHF
    hp1 hag u hu rj hv0 hoT hpW rpc
  rw [e] at H
  exact ⟨_, rj, H⟩

end Found.Pnp1725

#print axioms Found.Pnp1725.hon_all
