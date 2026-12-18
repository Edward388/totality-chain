/-
  T330 piece 1714. found/Pnp1714 -- the readout hypotheses of one honest item (route (a)-2, PNP_MAP note 91
  progress 363, completeness step H6s-8c): with the readout slot constants of the honest node layout
  (Q0 = K0 at r B, Q1 = P1 at r B + s, Cl = psO = C0, psG = Ps), the readout fields of the item equal to
  bitsW W of the honest skip kk and count (binV of hv1) (Pnp1713), the claimed node of the first claim
  in the layout, the window starts below 2^(s + W), 2^s < 2^W, empty initial registers and the block
  output u r of every register with St (v + 1) = u r ++ bot (St v), the hypothesis HO of honI_item3
  (Pnp1712) holds at node bits jv with v = binV jv (ho_of): the count matches the low cell, the claim
  cell is off or decodes to the claimed node with the skip equation (skip_eq), and the readout check
  passes on the padded value tables (ro_some, ro_none).

  ho_of.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1713
import found.Pnp1712

namespace Found.Pnp1714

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

theorem ho_of (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b s W V h : Nat) (c : Cfg)
    (xs : List (List Bool)) (k n W0 Q0 Lp B T : Nat) (g : Nat -> Bool) (Vs : List Nat)
    (Fall : List (List Bool)) (vpc vpd : Nat -> List Bool) (jv : List Bool) (Q : Nat)
    (hs : forall q, q < n -> strAt xs k q =
      some (putAll (allC (p2 Lp) (nodeLay s W B T (hv1 mw xw p b s W c) (hv2 mw xw p b s W c) (hv3 mw xw p b s W c)
        (hv4 mw xw p b s V c) (hv5 mw xw p b s V c) (hv6 mw xw p b s h c) vpc vpd) Vs) (putFs Q0 W0 Fall g) q))
    (hd : DistN Vs) (hg : forall w, MemN w Vs -> GapFrom (p2 Lp) w 0 (nodeLay s W B T (hv1 mw xw p b s W c)
        (hv2 mw xw p b s W c) (hv3 mw xw p b s W c) (hv4 mw xw p b s V c) (hv5 mw xw p b s V c) (hv6 mw xw p b s h c) vpc vpd))
    (hv : MemN (binV jv) Vs) (ho : forall i, i < T -> i * B + s + W + W + W + W < p2 Lp)
    (hsW : s <= W) (hV : V + 1 = W) (hh : h + h = W)
    (hlen : forall r i, (nodeV mw xw p b (pw 2 s) c r i).length <= h)
    (hN : forall (u : List Bool) (o : Nat), MemN (binV u) Vs -> o < p2 Lp -> o + p2 Lp * binV u + W <= n)
    (h1 : 1 <= pw 2 s) (hsz : mw + b <= pw 2 s) (hS : pw 2 s < pw 2 W)
    (hB : forall r x, beta mw xw p b (pw 2 s) c r x < pw 2 (s + W)) (h0 : forall r, r < T -> c.regs r = [])
    (hcl : forall r, r < T ->
      MemN (cn (cl0 mw xw p b (pw 2 s) c (binV jv) r)) Vs /\ cn (cl0 mw xw p b (pw 2 s) c (binV jv) r) < pw 2 V)
    (RG : Nat -> List Bool)
    (hR : forall r, r < T ->
      (St mw xw p b c (binV jv + 1)).regs r = RG r ++ bot (pw 2 s) ((St mw xw p b c (binV jv)).regs r))
    (HFo : forall r, r < T ->
      rdL xs k (Q + (2 + 8 * T + 2 * r + 0) * W) W [] = bitsW W (kk mw xw p b s c r (binV jv)) /\
      rdL xs k (Q + (2 + 8 * T + 2 * r + 1) * W) W [] = bitsW W (binV (hv1 mw xw p b s W c r (binV jv)))) :
    forall r, r < T ->
      rdL xs k (Q + (2 + 8 * T + 2 * r + 0) * W) W [] = bitsW W (kk mw xw p b s c r (binV jv)) /\
      rdL xs k (Q + (2 + 8 * T + 2 * r + 1) * W) W [] = bitsW W (binV (hv1 mw xw p b s W c r (binV jv))) /\
      binV (bitsW W (binV (hv1 mw xw p b s W c r (binV jv)))) = binV (rdL xs k (binV (rA (bin Lp (r * B)) jv)) s []) /\
      ((Exists fun v => rdL xs k (binV (rA (bin Lp (r * B + s + W + W)) jv)) W [] = false :: v) \/
        Exists fun L => rdL xs k (binV (rA (bin Lp (r * B + s + W + W)) jv)) W [] = true :: L /\
          binV (bitsW W (kk mw xw p b s c r (binV jv))) + pw 2 s * binV (rdL xs k (binV (rA (bin Lp (r * B + s)) L)) W []) =
            pw 2 s * binV (rdL xs k (binV (rA (bin Lp (r * B + s)) jv)) W [])) /\
      Exists fun u0 : List Bool => Exists fun l0 : List (Option Bool) => Exists fun lo : List (Option Bool) =>
        fixC (rdL xs k (binV (rA (bin Lp (r * B + s + W + W)) jv)) W []) = some u0 /\
        lstC xs k W (bin Lp (r * B + s + W + W)) (bin Lp (r * B + s + W + W + W + W)) jv = encC l0 /\
        ownO xs k W (bin Lp (r * B + s + W + W + W + W)) jv = encC lo /\
        okCP (binV (bitsW W (binV (hv1 mw xw p b s W c r (binV jv)))))
          (dropC (binV (bitsW W (kk mw xw p b s c r (binV jv)))) l0) lo (RG r) = true := by
  intro r hr
  have six := fun (u : List Bool) (hu : MemN (binV u) Vs) =>
    Found.Pnp1708.hon_six mw xw p b s W V h c xs k n W0 Q0 Lp B T r g Vs Fall u vpc vpd hs hd hg hu hr (ho r hr)
      hsW hV hh (hlen r) (fun o ho' => hN u o hu ho')
  obtain ⟨m0, l0⟩ := hcl r hr
  have b0 := Found.Pnp1709.binV_sdec V _ l0
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := six jv hv
  have S0 := six (sdec V (cl0 mw xw p b (pw 2 s) c (binV jv) r)) (by rw [b0]; exact m0)
  rw [b0] at S0
  have f0 : fixC (hv4 mw xw p b s V c r (binV jv)) = some (sdec V (cl0 mw xw p b (pw 2 s) c (binV jv) r)) :=
    Found.Pnp1709.fixC_sdec V (cl0 mw xw p b (pw 2 s) c (binV jv) r)
  have hb : b <= pw 2 s := Nat.le_trans (Nat.le_add_left b mw) hsz
  have lowlt : binV (hv1 mw xw p b s W c r (binV jv)) < pw 2 W := by
    have q := Found.Pnp1373.binV_lt (hv1 mw xw p b s W c r (binV jv))
    have e : (hv1 mw xw p b s W c r (binV jv)).length = s := Found.Pnp1703.len_skLo _ _ _
    rw [e] at q; exact Nat.lt_trans q hS
  obtain ⟨fo, ff⟩ := HFo r hr
  refine ⟨fo, ff, ?_, ?_, ⟨sdec V (cl0 mw xw p b (pw 2 s) c (binV jv) r),
    padV h (nodeV mw xw p b (pw 2 s) c r (cn (cl0 mw xw p b (pw 2 s) c (binV jv) r))),
    padV h (nodeV mw xw p b (pw 2 s) c r (binV jv)), by rw [q4]; exact f0, ?_, q6, ?_⟩⟩
  · rw [Found.Pnp1385.binV_bitsW W _ lowlt, q1]
  · rw [q4]
    show (Exists fun v => Found.Pnp1702.clmB V (cl0 mw xw p b (pw 2 s) c (binV jv) r) = false :: v) \/
      Exists fun L => Found.Pnp1702.clmB V (cl0 mw xw p b (pw 2 s) c (binV jv) r) = true :: L /\ _
    cases e : cl0 mw xw p b (pw 2 s) c (binV jv) r with
    | none => exact Or.inl ⟨_, rfl⟩
    | some w0 =>
      refine Or.inr ⟨Found.Pnp1385.bitsW V w0, rfl, ?_⟩
      have S0' := S0
      rw [e] at S0'
      have bw : binV (Found.Pnp1385.bitsW V w0) = w0 := by
        have q := Found.Pnp1709.binV_sdec V (some w0) (by rw [<- e]; exact l0)
        exact q
      have sk := Found.Pnp1713.skip_eq mw xw p b s W c r (binV jv) w0 hb h1 (hB r) e
      have kle : kk mw xw p b s c r (binV jv) < pw 2 W := by
        obtain ⟨d, hd⟩ := Found.Pnp1669.src_first mw xw p b (pw 2 s) c r (binV jv) w0 hb h1 e
        have ek : kk mw xw p b s c r (binV jv) = pw 2 s * Found.Pnp1372.bitN d := by
          show pw 2 s * (_ - Found.Pnp707.segI (pw 2 s) (beta mw xw p b (pw 2 s) c r (cn (cl0 mw xw p b (pw 2 s) c (binV jv) r)))) = _
          rw [e]; exact congrArg (fun t => pw 2 s * t) (Found.Pnp1713.sub_bit _ _ _ hd)
        rw [ek]
        cases d with
        | false => exact Nat.lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_of_le_of_lt (Nat.zero_le _) hS)
        | true => exact Nat.lt_of_le_of_lt (Nat.le_of_eq (Nat.mul_one (pw 2 s))) hS
      have r2 := S0'.2.1
      show binV (bitsW W (kk mw xw p b s c r (binV jv))) +
        pw 2 s * binV (rdL xs k (binV (rA (bin Lp (r * B + s)) (sdec V (some w0)))) W []) = _
      rw [r2, q2, Found.Pnp1385.binV_bitsW W _ kle]
      exact sk
  · show rdL xs k (binV (rA _ (Found.Pnp1357.fldC (fixC (rdL xs k (binV (rA _ jv)) W []))))) W [] = _
    rw [q4, f0]; exact S0.2.2.2.2.2
  · rw [Found.Pnp1385.binV_bitsW W _ lowlt]
    cases e : cl0 mw xw p b (pw 2 s) c (binV jv) r with
    | none =>
      exact Found.Pnp1713.ro_none mw xw p b s W h c r (binV jv) (RG r) hsz h1 (hB r _) (h0 r hr) _ _ (hR r hr) e
    | some w0 =>
      have kle : kk mw xw p b s c r (binV jv) < pw 2 W := by
        obtain ⟨d, hd⟩ := Found.Pnp1669.src_first mw xw p b (pw 2 s) c r (binV jv) w0 hb h1 e
        have ek : kk mw xw p b s c r (binV jv) = pw 2 s * Found.Pnp1372.bitN d := by
          show pw 2 s * (_ - Found.Pnp707.segI (pw 2 s) (beta mw xw p b (pw 2 s) c r (cn (cl0 mw xw p b (pw 2 s) c (binV jv) r)))) = _
          rw [e]; exact congrArg (fun t => pw 2 s * t) (Found.Pnp1713.sub_bit _ _ _ hd)
        rw [ek]
        cases d with
        | false => exact Nat.lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_of_le_of_lt (Nat.zero_le _) hS)
        | true => exact Nat.lt_of_le_of_lt (Nat.le_of_eq (Nat.mul_one (pw 2 s))) hS
      rw [Found.Pnp1385.binV_bitsW W _ kle]
      exact Found.Pnp1713.ro_some mw xw p b s W h c r (binV jv) w0 (RG r) hsz h1 (hB r _) (hR r hr) e

end Found.Pnp1714

#print axioms Found.Pnp1714.ho_of
