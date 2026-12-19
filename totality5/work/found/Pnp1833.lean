/-
  T330 piece 1833. found/Pnp1833 -- the readout pre-check of an item from the table facts (route (a)-2,
  PNP_MAP note 91 progress 490, completeness step H9d1e25-6b): the honest cell condition HonI (Pnp1650)
  asks for the pre-check coRd of every register r (Pnp1596) with the checker's families Q0 = psK,
  Q1 = P1, Cl = C0. With the own key bitsW (V + 1) w, the honest readout fields (skip bitsW W (kk r w),
  Pnp1713, and a count field of value skLo of the window start), the passed claim check of slot 0 and
  the table skeleton true up to w: the claim cell is clmB V (cl0 w r) (clm_cell, Pnp1816); with no claim
  it starts with false; with a claim w0 <= w its tail is bitsW V w0 and the high chunks read through
  P1 at w0 and at w are the true ones (slot_cellsV, Pnp1827), so the skip equation is skip_eq (Pnp1713);
  coRd_place2 (Pnp1712) then gives the pre-check (coRd_tab).

  coRd_tab.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1827
import found.Pnp1822
import found.Pnp1816
import found.Pnp1712
import found.Pnp1713

namespace Found.Pnp1833

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns binV)
open Found.Pnp1179 (pw)
open Found.Pnp1249 (beta)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1385 (bitsW)
open Found.Pnp1430 (fN)
open Found.Pnp1437 (itemP)
open Found.Pnp1471 (Cof)
open Found.Pnp1286 (LCk)
open Found.Pnp1357 (fixC)
open Found.Pnp1702 (clmB)
open Found.Pnp1703 (skLo skHi)
open Found.Pnp1705 (cl0)
open Found.Pnp1709 (cn)
open Found.Pnp707 (segI)
open Found.Pnp1245 (touchS)
open Found.Pnp1713 (kk)

theorem coRd_tab (xs : List (List Bool)) (k s V T K Q : Nat) (C0 psK P1 P2 psC : Nat -> List Bool)
    (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b : Nat) (c : Cfg) (w r : Nat) (f : List Bool)
    (hkey : fN xs k Q (V + 1) 0 = bitsW (V + 1) w) (hwW : w < pw 2 (V + 1)) (hwV : w < pw 2 V) (hr : r < K)
    (hn1 : (P1 r).length = (psK r).length) (hn2 : (P2 r).length = (psK r).length)
    (hv1 : Found.Pnp676.val (P1 r) = Found.Pnp676.val (psK r) + s)
    (hv2 : Found.Pnp676.val (P2 r) = Found.Pnp676.val (psK r) + s + (V + 1))
    (h1 : 1 <= pw 2 s) (hb : b <= pw 2 s) (hB : forall x, beta mw xw p b (pw 2 s) c r x < pw 2 (s + (V + 1)))
    (hH : forall v, v <= w -> Found.Pnp1387.skH s K (Found.Pnp1415.tbT xs k psK s (V + 1) (V + 1)) v =
      Found.Pnp1254.skT mw xw p b (pw 2 s) c K v)
    (hC0 : C0 r = psC (2 * r + 0))
    (hf0 : Found.Pnp1359.optB (fixC (rdL xs k (binV (rA (psC (2 * r + 0)) (bitsW (V + 1) w))) (V + 1) [])) = true)
    (hl0 : forall w',
      LCk (touchS mw xw p b (pw 2 s) c r (segI (pw 2 s) (beta mw xw p b (pw 2 s) c r w))) w
        (Cof xs k (V + 1) (V + 1) psC w r 0).1 (Cof xs k (V + 1) (V + 1) psC w r 0).2 w')
    (h0f : rdL xs k (Q + (2 + 8 * T + 2 * r + 0) * (V + 1)) (V + 1) [] = bitsW (V + 1) (kk mw xw p b s c r w))
    (hkv : kk mw xw p b s c r w < pw 2 (V + 1))
    (h1f : rdL xs k (Q + (2 + 8 * T + 2 * r + 1) * (V + 1)) (V + 1) [] = f)
    (hf : binV f = binV (skLo s (V + 1) (beta mw xw p b (pw 2 s) c r w))) :
    Found.Pnp1596.coRd xs k s (V + 1) (V + 1) (itemP Q (V + 1) + 8 * (V + 1) * T) psK P1 C0
      (fN xs k Q (V + 1) 0) r = true := by
  have sc := Found.Pnp1827.slot_cellsV xs k psK P1 P2 s (V + 1) K mw xw p b c w r (bitsW (V + 1) w) hr
    hn1 hn2 hv1 hv2 (Found.Pnp1385.binV_bitsW (V + 1) w hwW) h1 (hB w) (hH w (Nat.le_refl w))
  have hcl : rdL xs k (binV (rA (C0 r) (fN xs k Q (V + 1) 0))) (V + 1) [] = clmB V (cl0 mw xw p b (pw 2 s) c w r) := by
    rw [hkey, hC0]
    exact Found.Pnp1816.clm_cell xs k (V + 1) V psC w r 0 _ w hf0 hl0
  have hcw : cn (cl0 mw xw p b (pw 2 s) c w r) <= w := Found.Pnp1822.cn_le _ w
  apply Found.Pnp1712.coRd_place2 xs k s (V + 1) Q T psK P1 C0 (fN xs k Q (V + 1) 0) r
    (bitsW (V + 1) (kk mw xw p b s c r w)) f h0f h1f
  · rw [hf, hkey, sc.1]
  · cases e : cl0 mw xw p b (pw 2 s) c w r with
    | none =>
      exact Or.inl ⟨Found.Pnp1349.zsL V, by rw [hcl, e]; rfl⟩
    | some w0 =>
      refine Or.inr ⟨bitsW V w0, by rw [hcl, e]; rfl, ?_⟩
      have hw0 : w0 <= w := by rw [e] at hcw; exact hcw
      have sc0 := Found.Pnp1827.slot_cellsV xs k psK P1 P2 s (V + 1) K mw xw p b c w0 r (bitsW V w0) hr
        hn1 hn2 hv1 hv2 (Found.Pnp1385.binV_bitsW V w0 (Nat.lt_of_le_of_lt hw0 hwV)) h1 (hB w0) (hH w0 hw0)
      rw [hkey, sc0.2.1, sc.2.1, Found.Pnp1385.binV_bitsW (V + 1) _ hkv]
      exact Found.Pnp1713.skip_eq mw xw p b s (V + 1) c r w w0 hb h1 hB e

end Found.Pnp1833

#print axioms Found.Pnp1833.coRd_tab
