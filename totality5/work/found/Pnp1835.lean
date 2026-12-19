/-
  T330 piece 1835. found/Pnp1835 -- the readout facts of an item from the table fact (route (a)-2,
  PNP_MAP note 91 progress 492, completeness step H9d1e25-6d): the window start beta splits as
  binV skLo + 2^s binV skHi (sk_dec, Pnp1703) and its segment index is binV skHi (sk_seg), so the segment
  bottom lowS (Pnp1251) plus the low part is beta (low_cnt). An item whose readout skip field is
  bitsW W (kk r w) and whose count field has the value of skLo of the window start then meets the
  hypotheses of item_ok (Pnp1812; fields through out_read, Pnp1683), and with the table fact TabH of
  node w and the block output equation it passes the readout check okOC of every register r < T with
  the true block output: the hypothesis hokc of honI_tabF (Pnp1834) (okOC_all).

  low_cnt, okOC_all.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1812
import found.Pnp1683
import found.Pnp1703

namespace Found.Pnp1835

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns binV)
open Found.Pnp671 (bot)
open Found.Pnp1179 (pw)
open Found.Pnp1244 (St)
open Found.Pnp1249 (beta)
open Found.Pnp1251 (lowS)
open Found.Pnp1289 (rdL)
open Found.Pnp1385 (bitsW)
open Found.Pnp1437 (itemP)
open Found.Pnp1703 (skLo skHi)
open Found.Pnp1713 (kk)

theorem low_cnt (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b s W : Nat) (c : Cfg) (r w : Nat)
    (hB : beta mw xw p b (pw 2 s) c r w < pw 2 (s + W)) (h1 : 1 <= pw 2 s) :
    lowS mw xw p b (pw 2 s) c r w + binV (skLo s W (beta mw xw p b (pw 2 s) c r w)) =
      beta mw xw p b (pw 2 s) c r w := by
  show Found.Pnp707.segI (pw 2 s) (beta mw xw p b (pw 2 s) c r w) * pw 2 s + _ = _
  rw [Found.Pnp1703.sk_seg s W _ hB h1, Nat.mul_comm, Nat.add_comm]
  exact (Found.Pnp1703.sk_dec s W _ hB).symm

theorem okOC_all (xs : List (List Bool)) (k W K T Q : Nat) (psO psG : Nat -> List Bool) (jv : List Bool)
    (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b s : Nat) (c : Cfg) (w : Nat)
    (out : Nat -> List Bool) (ff : Nat -> List Bool)
    (hTK : forall r, r < T -> r < K)
    (hT : Found.Pnp1812.TabH xs k W K psO psG jv mw xw p b s c w)
    (h0f : forall r, r < T -> rdL xs k (Q + (2 + 8 * T + 2 * r + 0) * W) W [] = bitsW W (kk mw xw p b s c r w))
    (hkv : forall r, r < T -> kk mw xw p b s c r w < pw 2 W)
    (h1f : forall r, r < T -> rdL xs k (Q + (2 + 8 * T + 2 * r + 1) * W) W [] = ff r)
    (hff : forall r, r < T -> binV (ff r) = binV (skLo s W (beta mw xw p b (pw 2 s) c r w)))
    (hB : forall r, r < T -> beta mw xw p b (pw 2 s) c r w < pw 2 (s + W)) (h1 : 1 <= pw 2 s)
    (hR : forall r, r < T -> (St mw xw p b c (w + 1)).regs r = out r ++ bot (pw 2 s) ((St mw xw p b c w).regs r)) :
    forall r, r < T -> Found.Pnp1361.okOC xs k (Found.Pnp1362.oC (itemP Q W + 8 * W * T) W r) W W (psO r) (psG r) jv
      (out r) = true := by
  intro r hr
  apply Found.Pnp1812.item_ok xs k W K psO psG jv mw xw p b s c w r _ W (hTK r hr) (out r) hT
    (Found.Pnp1683.out_read xs k Q W T r 0 _ (h0f r hr)) (hkv r hr) _ (hR r hr)
  rw [Found.Pnp1683.out_read xs k Q W T r 1 _ (h1f r hr), hff r hr]
  exact low_cnt mw xw p b s W c r w (hB r hr) h1

end Found.Pnp1835

#print axioms Found.Pnp1835.low_cnt
#print axioms Found.Pnp1835.okOC_all
