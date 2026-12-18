/-
  T330 piece 1727. found/Pnp1727 -- the honest value pass (route (a)-2, PNP_MAP note 91 progress 376,
  completeness step H6w-2): hon_all (Pnp1725) by position: with the item list of ex_itemsI (Pnp1726),
  item j sits at Q0 + |pre0| W + j itemL, its block number field is bitsW W (nthN l j + 1) and it meets
  HonI with the simulation configuration cf at that position, cf q = tops sz (St (binV (fN q))) (hon_allI).
  For a strictly increasing node list, with no J entry equal to an item node, the reject reason VWhy of
  the value pass (Pnp1642) is false (no_vwhy_hon, through no_vwhy of Pnp1650).

  hon_allI, no_vwhy_hon.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1725
import found.Pnp1726

namespace Found.Pnp1727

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

open Found.Pnp1725 (SlH)
open Found.Pnp1726 (nthN IncL)
open Found.Pnp1438 (itemL)

theorem hon_allI (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b s W V h B T Lp : Nat) (c : Cfg)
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
    (forall u, MemN u l -> u + 1 < pw 2 W /\ MemN u Vs /\ MemN (u + 1) Vs /\
      (forall i, i < T ->
      MemN (cn (cl0 mw xw p b (pw 2 s) c (u + 1) i)) Vs /\ cn (cl0 mw xw p b (pw 2 s) c (u + 1) i) < pw 2 V /\
      MemN (cn (cl1 mw xw p b (pw 2 s) c (u + 1) i)) Vs /\ cn (cl1 mw xw p b (pw 2 s) c (u + 1) i) < pw 2 V)) ->
    forall j, j < l.length -> fN xs k (Q0 + pre0.length * W + j * itemL W T) W 0 = bitsW W (nthN l j + 1) /\
    HonI xs k s W T mw b (bin Lp (T * B)) (bin Lp (T * B + W)) (fun i => bin Lp (i * B + s + W + W))
      (fun i => bin Lp (i * B + s + W + W + W)) (fun i => bin Lp (i * B + s + W + W + W + W)) (fun i => bin Lp (i * B))
      (fun i => bin Lp (i * B + s)) (fun i => bin Lp (i * B + s + W)) (fun i => bin Lp (i * B + s))
      (fun i => bin Lp (i * B + s + W + W)) (fun i => bin Lp (i * B + s + W + W + W + W)) (fun i => bin Lp (i * B))
      (fun i => bin Lp (i * B + s)) (fun i => bin Lp (i * B + s + W + W)) p (Q0 + pre0.length * W + j * itemL W T)
      (tops (pw 2 s) (St mw xw p b c (binV (fN xs k (Q0 + pre0.length * W + j * itemL W T) W 0)))) := by
  obtain ⟨Fs, lF, wF, pF⟩ := Found.Pnp1726.ex_itemsI W (2 + (8 * T + 2 * T)) (ItemOk mw xw p b s W V T c) l
    (fun u _ => Found.Pnp1724.item_ex mw xw p b s W V T c u hb h1 hW hS hB)
  refine ⟨Fs, lF, wF, ?_⟩
  intro xs k n Q0 g Vs hs hd hg hq w0 hn ho hV hh hlen hN hsz h0 hp1 hag hoT hpW hU j hj
  obtain ⟨pre, Fv, rest, eF, lp, lv, ⟨recs, eV, lr, okr⟩⟩ := pF j hj
  obtain ⟨hu, hv0, hm1, hcl⟩ := hU (nthN l j) (Found.Pnp1726.mem_nth l j hj)
  have eQ : Q0 + (pre0 ++ pre).length * W = Q0 + pre0.length * W + j * itemL W T := by
    rw [Found.Pnp1674.len_appL, lp]
    show Q0 + (pre0.length + j * (2 + (8 * T + 2 * T))) * W = Q0 + pre0.length * W + j * (1 * W + 1 * W + 8 * W * T + T * (2 * W))
    generalize pre0.length = P0
    lib_nat
  have eA : pre0 ++ Fs = (pre0 ++ pre) ++ (itF (bitsW W (nthN l j + 1)) (bitsW W (PCt mw xw p b c (nthN l j))) recs
      (roL (fun r => bitsW W (kk mw xw p b s c r (nthN l j + 1))) (fun r => bitsW W (binV (hv1 mw xw p b s W c r (nthN l j + 1)))) T) ++ rest) := by
    rw [eF, <- eV, Found.Pnp1722.app_assoc']
  have hs2 : forall q, q < n -> strAt xs k q = some (putAll (allC (p2 Lp) (SlH mw xw p b s W V h B T c) Vs)
      (putFs Q0 W ((pre0 ++ pre) ++ (itF (bitsW W (nthN l j + 1)) (bitsW W (PCt mw xw p b c (nthN l j))) recs
      (roL (fun r => bitsW W (kk mw xw p b s c r (nthN l j + 1))) (fun r => bitsW W (binV (hv1 mw xw p b s W c r (nthN l j + 1)))) T) ++ rest)) g) q) := by
    intro q hq'; rw [<- eA]; exact hs q hq'
  have wA : AllW W ((pre0 ++ pre) ++ (itF (bitsW W (nthN l j + 1)) (bitsW W (PCt mw xw p b c (nthN l j))) recs
      (roL (fun r => bitsW W (kk mw xw p b s c r (nthN l j + 1))) (fun r => bitsW W (binV (hv1 mw xw p b s W c r (nthN l j + 1)))) T) ++ rest)) := by
    rw [<- eA]; exact Found.Pnp1674.allW_app W _ _ w0 wF
  have nA : Q0 + ((pre0 ++ pre).length + (2 + (8 * T + 2 * T))) * W <= n := by
    have lFs : Fs.length = pre.length + (2 + (8 * T + 2 * T)) + rest.length := by
      rw [eF, Found.Pnp1674.len_appL, Found.Pnp1674.len_appL, lv]; exact (Nat.add_assoc _ _ _).symm
    have le1 : pre.length + (2 + (8 * T + 2 * T)) <= l.length * (2 + (8 * T + 2 * T)) := by
      rw [<- lF, lFs]; exact Nat.le_add_right _ _
    rw [Found.Pnp1674.len_appL, Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right W (Nat.add_le_add_left le1 _)) Q0) hn
  obtain ⟨rj, rpc, rHF, rHFo⟩ := Found.Pnp1721.it_reads xs k n W (p2 Lp) Q0 g (SlH mw xw p b s W V h B T c) Vs
    (pre0 ++ pre) rest recs (bitsW W (nthN l j + 1)) (bitsW W (PCt mw xw p b c (nthN l j)))
    (fun r => bitsW W (kk mw xw p b s c r (nthN l j + 1))) (fun r => bitsW W (binV (hv1 mw xw p b s W c r (nthN l j + 1)))) T
    hs2 hg hq wA lr nA
  have e : binV (fN xs k (Q0 + (pre0 ++ pre).length * W) W 0) = nthN l j + 1 := by
    rw [rj]; exact Found.Pnp1385.binV_bitsW W _ hu
  have H := Found.Pnp1720.hon_item_true mw xw p b s W V h c xs k n W Q0 Lp B T g Vs (pre0 ++ Fs)
    (Q0 + (pre0 ++ pre).length * W) hs hd hg (by rw [e]; exact hm1) ho (Nat.le_trans (Nat.le_add_right s 2) hW)
    hV hh hlen hN h1 hsz hS hB h0 (by rw [e]; exact rHFo) (by rw [e]; exact hcl) recs (by rw [e]; exact okr) rHF
    hp1 hag (nthN l j) hu rj hv0 hoT hpW rpc
  rw [eQ] at rj H
  exact ⟨rj, H⟩

theorem no_vwhy_hon (xs : List (List Bool)) (k s W T m b : Nat) (ps psPd : List Bool)
    (C0 C1 Ps K0 P1 P2 Hh psO psG Q0 Q1 Cl : Nat -> List Bool) (Pg : List IIns) (cf : Nat -> Cfg) (PJ nJ Q : Nat)
    (l : List Nat) (hinc : IncL l) (hW : forall j, j < l.length -> nthN l j + 1 < pw 2 W)
    (H : forall j, j < l.length -> fN xs k (Q + j * itemL W T) W 0 = bitsW W (nthN l j + 1) /\
      HonI xs k s W T m b ps psPd C0 C1 Ps K0 P1 P2 Hh psO psG Q0 Q1 Cl Pg (Q + j * itemL W T) (cf (Q + j * itemL W T)))
    (hJ : forall j, j < l.length -> forall e, e < nJ -> binV (Found.Pnp1446.jE xs k PJ W e) ≠ nthN l j + 1) :
    Not (Found.Pnp1642.VWhy xs k s W T m b ps psPd C0 C1 Ps K0 P1 P2 Hh psO psG Q0 Q1 Cl Pg cf PJ nJ Q l.length) := by
  have ev : forall j, j < l.length -> binV (fN xs k (Q + j * itemL W T) W 0) = nthN l j + 1 := fun j hj => by
    rw [(H j hj).1]; exact Found.Pnp1385.binV_bitsW W _ (hW j hj)
  apply Found.Pnp1650.no_vwhy xs k s W T m b ps psPd C0 C1 Ps K0 P1 P2 Hh psO psG Q0 Q1 Cl Pg cf PJ nJ Q l.length
    (fun j hj => (H j hj).2)
  · intro j hj e he; rw [ev j hj]; exact hJ j hj e he
  · intro j hj
    rw [ev j (Nat.lt_trans (Nat.lt_succ_self j) hj), ev (j + 1) hj]
    exact Nat.succ_lt_succ (Found.Pnp1726.inc_nth l j hinc hj)

end Found.Pnp1727

#print axioms Found.Pnp1727.hon_allI
#print axioms Found.Pnp1727.no_vwhy_hon
