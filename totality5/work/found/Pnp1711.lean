/-
  T330 piece 1711. found/Pnp1711 -- the record hypotheses of one honest item (route (a)-2, PNP_MAP note 91
  progress 360, completeness step H6s-7l): with the slot constants bin Lp of the offsets of the honest
  node layout (K0 at i B, P1 = Hh at i B + s, P2, C0, C1, Ps every W after), the claimed nodes cn of
  both claims of every register in the layout and below 2^V, and every pointer cell inside the string,
  the hypothesis HR of honI_item2 (Pnp1691) holds for the item at node bits jv (hr_of): the claim cells
  read as clmB of the true claims and decode to sdec (Pnp1709), the high chunk slot at the decoded claim
  reads the claimed node's high chunk, the own cells read as hv1, hv2, hv3 (Pnp1708), the record checks
  accept given a record list recs with RecOk on these values and item fields equal to recs (from
  recs_honR, Pnp1707), and okRC accepts (okRC_gen, Pnp1690: both claim loads read a padded encC table
  cell).

  hr_of.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1710

namespace Found.Pnp1711

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns strAt binV)
open Found.Pnp1179 (pw)
open Found.Pnp1251 (nodeV)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1317 (encC)
open Found.Pnp1357 (fixC)
open Found.Pnp1430 (fN)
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

theorem hr_of (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b s W V h : Nat) (c : Cfg)
    (xs : List (List Bool)) (k n W0 Q0 Lp B T : Nat) (g : Nat -> Bool) (Vs : List Nat)
    (Fall : List (List Bool)) (vpc vpd : Nat -> List Bool) (jv : List Bool) (recs : List (List Bool)) (P : Nat)
    (hs : forall q, q < n -> strAt xs k q =
      some (putAll (allC (p2 Lp) (nodeLay s W B T (hv1 mw xw p b s W c) (hv2 mw xw p b s W c) (hv3 mw xw p b s W c)
        (hv4 mw xw p b s V c) (hv5 mw xw p b s V c) (hv6 mw xw p b s h c) vpc vpd) Vs) (putFs Q0 W0 Fall g) q))
    (hd : DistN Vs) (hg : forall w, MemN w Vs -> GapFrom (p2 Lp) w 0 (nodeLay s W B T (hv1 mw xw p b s W c)
        (hv2 mw xw p b s W c) (hv3 mw xw p b s W c) (hv4 mw xw p b s V c) (hv5 mw xw p b s V c) (hv6 mw xw p b s h c) vpc vpd))
    (hv : MemN (binV jv) Vs) (ho : forall i, i < T -> i * B + s + W + W + W + W < p2 Lp)
    (hsW : s <= W) (hV : V + 1 = W) (hh : h + h = W)
    (hlen : forall r i, (nodeV mw xw p b (pw 2 s) c r i).length <= h)
    (hN : forall (u : List Bool) (o : Nat), MemN (binV u) Vs -> o < p2 Lp -> o + p2 Lp * binV u + W <= n)
    (hcl : forall i, i < T ->
      MemN (cn (cl0 mw xw p b (pw 2 s) c (binV jv) i)) Vs /\ cn (cl0 mw xw p b (pw 2 s) c (binV jv) i) < pw 2 V /\
      MemN (cn (cl1 mw xw p b (pw 2 s) c (binV jv) i)) Vs /\ cn (cl1 mw xw p b (pw 2 s) c (binV jv) i) < pw 2 V)
    (hrec : forall i, i < T -> Found.Pnp1676.RecOk (hv4 mw xw p b s V c i (binV jv)) (hv5 mw xw p b s V c i (binV jv))
      (hv2 mw xw p b s W c i (cn (cl0 mw xw p b (pw 2 s) c (binV jv) i))) (hv2 mw xw p b s W c i (binV jv))
      (hv2 mw xw p b s W c i (cn (cl1 mw xw p b (pw 2 s) c (binV jv) i))) (hv1 mw xw p b s W c i (binV jv))
      (hv3 mw xw p b s W c i (binV jv)) (fun j => nthL recs (8 * i + j)))
    (HF : forall i, i < T -> forall j, j < 8 -> fN xs k (P + 8 * W * i) W j = nthL recs (8 * i + j)) :
    forall i, i < T ->
      rdL xs k (binV (rA (bin Lp (i * B + s + W + W)) jv)) W [] = hv4 mw xw p b s V c i (binV jv) /\
      rdL xs k (binV (rA (bin Lp (i * B + s + W + W + W)) jv)) W [] = hv5 mw xw p b s V c i (binV jv) /\
      fixC (hv4 mw xw p b s V c i (binV jv)) = some (sdec V (cl0 mw xw p b (pw 2 s) c (binV jv) i)) /\
      fixC (hv5 mw xw p b s V c i (binV jv)) = some (sdec V (cl1 mw xw p b (pw 2 s) c (binV jv) i)) /\
      rdL xs k (binV (rA (bin Lp (i * B + s)) (sdec V (cl0 mw xw p b (pw 2 s) c (binV jv) i)))) W [] =
        hv2 mw xw p b s W c i (cn (cl0 mw xw p b (pw 2 s) c (binV jv) i)) /\
      rdL xs k (binV (rA (bin Lp (i * B + s)) (sdec V (cl1 mw xw p b (pw 2 s) c (binV jv) i)))) W [] =
        hv2 mw xw p b s W c i (cn (cl1 mw xw p b (pw 2 s) c (binV jv) i)) /\
      rdL xs k (binV (rA (bin Lp (i * B + s)) jv)) W [] = hv2 mw xw p b s W c i (binV jv) /\
      rdL xs k (binV (rA (bin Lp (i * B)) jv)) s [] = hv1 mw xw p b s W c i (binV jv) /\
      rdL xs k (binV (rA (bin Lp (i * B + s + W)) jv)) W [] = hv3 mw xw p b s W c i (binV jv) /\
      (forall j, j < 8 -> fN xs k (P + 8 * W * i) W j = nthL recs (8 * i + j)) /\
      Found.Pnp1676.RecOk (hv4 mw xw p b s V c i (binV jv)) (hv5 mw xw p b s V c i (binV jv))
        (hv2 mw xw p b s W c i (cn (cl0 mw xw p b (pw 2 s) c (binV jv) i))) (hv2 mw xw p b s W c i (binV jv))
        (hv2 mw xw p b s W c i (cn (cl1 mw xw p b (pw 2 s) c (binV jv) i))) (hv1 mw xw p b s W c i (binV jv))
        (hv3 mw xw p b s W c i (binV jv)) (fun j => nthL recs (8 * i + j)) /\
      Found.Pnp1359.okRC xs k W (bin Lp (i * B + s + W + W)) (bin Lp (i * B + s + W + W + W))
        (bin Lp (i * B + s + W + W + W + W)) jv = true := by
  intro i hi
  have six := fun (u : List Bool) (hu : MemN (binV u) Vs) =>
    Found.Pnp1708.hon_six mw xw p b s W V h c xs k n W0 Q0 Lp B T i g Vs Fall u vpc vpd hs hd hg hu hi (ho i hi)
      hsW hV hh (hlen i) (fun o ho' => hN u o hu ho')
  obtain ⟨m0, l0, m1, l1⟩ := hcl i hi
  have b0 := Found.Pnp1709.binV_sdec V _ l0
  have b1 := Found.Pnp1709.binV_sdec V _ l1
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := six jv hv
  have S0 := six (sdec V (cl0 mw xw p b (pw 2 s) c (binV jv) i)) (by rw [b0]; exact m0)
  have S1 := six (sdec V (cl1 mw xw p b (pw 2 s) c (binV jv) i)) (by rw [b1]; exact m1)
  rw [b0] at S0
  rw [b1] at S1
  have f0 : fixC (hv4 mw xw p b s V c i (binV jv)) = some (sdec V (cl0 mw xw p b (pw 2 s) c (binV jv) i)) :=
    Found.Pnp1709.fixC_sdec V (cl0 mw xw p b (pw 2 s) c (binV jv) i)
  have f1 : fixC (hv5 mw xw p b s V c i (binV jv)) = some (sdec V (cl1 mw xw p b (pw 2 s) c (binV jv) i)) :=
    Found.Pnp1709.fixC_sdec V (cl1 mw xw p b (pw 2 s) c (binV jv) i)
  refine ⟨q4, q5, f0, f1, S0.2.1, S1.2.1, q2, q1, q3, HF i hi, hrec i hi, ?_⟩
  apply Found.Pnp1690.okRC_gen xs k W _ _ _ jv _ _ (padV h (nodeV mw xw p b (pw 2 s) c i (cn (cl0 mw xw p b (pw 2 s) c (binV jv) i))))
    (padV h (nodeV mw xw p b (pw 2 s) c i (cn (cl1 mw xw p b (pw 2 s) c (binV jv) i))))
  · rw [q4]; exact f0
  · rw [q5]; exact f1
  · show rdL xs k (binV (rA _ (Found.Pnp1357.fldC (fixC (rdL xs k (binV (rA _ jv)) W []))))) W [] = _
    rw [q4, f0]; exact S0.2.2.2.2.2
  · show rdL xs k (binV (rA _ (Found.Pnp1357.fldC (fixC (rdL xs k (binV (rA _ jv)) W []))))) W [] = _
    rw [q5, f1]; exact S1.2.2.2.2.2

end Found.Pnp1711

#print axioms Found.Pnp1711.hr_of
