/-
  T330 piece 1751. found/Pnp1751 -- the checker's start of an item agrees with the true start of its
  node (route (a)-2, PNP_MAP note 91 progress 400, completeness step H6z-6): for an item at Q whose node
  field is j + 1, the configuration the checker rebuilds, cI wc with wc the window built on the skeleton
  table and the checker's values valsC, agrees on the pc and the registers below T with the true start
  tops (pw 2 s) (St (j + 1)). The four links are cI_eqv (Pnp1737: the item's records are in order and
  answered), win_congr (Pnp1738: the skeleton table is the true skeleton on the blocks up to j + 1),
  win_vals (Pnp1741: the checker's values read like the true predecessor values look valT (prH ..)),
  and win_ok (Pnp1257), joined by eqvK_chain (Pnp1744) (item_eqv).

  item_eqv.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1737
import found.Pnp1738
import found.Pnp1741
import found.Pnp1744
import found.Pnp1257

namespace Found.Pnp1751

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns binV)
open Found.Pnp1179 (pw)
open Found.Pnp743 (Val)
open Found.Pnp744 (EqvK)
open Found.Pnp690 (look)
open Found.Pnp671 (tops)
open Found.Pnp1244 (St)
open Found.Pnp1254 (skT)
open Found.Pnp741 (prH)
open Found.Pnp1255 (valT)
open Found.Pnp1387 (skH)
open Found.Pnp1415 (tbT)
open Found.Pnp1429 (EntOk)
open Found.Pnp1430 (fN)
open Found.Pnp1431 (allA)
open Found.Pnp1437 (itemP)
open Found.Pnp746 (winCfg)

theorem item_eqv (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b : Nat)
    (xs : List (List Bool)) (k : Nat) (psK : Nat -> List Bool) (s W K T : Nat) (hTK : T <= K) (hW : 1 <= W)
    (hsz : mw + b <= pw 2 s) (hb : 1 <= pw 2 s)
    (P1 P2 C0 C1 Ps : Nat -> List Bool)
    (hl1 : forall r, (P1 r).length = (psK r).length) (hl2 : forall r, (P2 r).length = (psK r).length)
    (hv1 : forall r, Found.Pnp676.val (P1 r) = Found.Pnp676.val (psK r) + s)
    (hv2 : forall r, Found.Pnp676.val (P2 r) = Found.Pnp676.val (psK r) + s + W)
    (Q j : Nat) (c : Cfg) (valsC : List Val) (hc : forall r, r < T -> c.regs r = []) (nk : Nat)
    (F0 F1 : Nat -> Bool) (L0 L1 : Nat -> List Bool) (U0 U1 : Nat -> Nat)
    (e0 : forall r, r < T -> EntOk xs k W s K psK valsC nk (C0 r) (Ps r) (fN xs k Q W 0) r 0 (F0 r) (L0 r) (U0 r))
    (e1 : forall r, r < T -> EntOk xs k W s K psK valsC nk (C1 r) (Ps r) (fN xs k Q W 0) r 1 (F1 r) (L1 r) (U1 r))
    (hacc : allA xs k s W (fN xs k Q W 0) (itemP Q W) C0 C1 Ps psK P1 P2 P1 T = true)
    (hj : binV (fN xs k Q W 0) = j + 1)
    (hpc : (winCfg c (pw 2 s) (skH s K (tbT xs k psK s W W)) valsC (j + 1)).pc = binV (fN xs k (Q + 1 * W) W 0))
    (hsk : forall u, u <= j + 1 -> skH s K (tbT xs k psK s W W) u = skT mw xw p b (pw 2 s) c K u)
    (hrd : Found.Pnp1741.ReadEq K valsC (look (valT mw xw p b (pw 2 s) c K) (prH (pw 2 s) K (skT mw xw p b (pw 2 s) c K) (j + 1)))) :
    EqvK T (Found.Pnp1528.cI (winCfg c (pw 2 s) (skH s K (tbT xs k psK s W W)) valsC (binV (fN xs k Q W 0)))
        xs k Q W T C0 C1 Ps)
      (tops (pw 2 s) (St mw xw p b c (j + 1))) := by
  have A := Found.Pnp1737.cI_eqv xs k psK s W K T hTK hW P1 P2 C0 C1 Ps hl1 hl2 hv1 hv2 Q c valsC hc nk F0 F1 L0 L1 U0 U1
    e0 e1 hacc _ rfl (by rw [hj]; exact hpc)
  rw [hj] at A
  rw [hj]
  exact Found.Pnp1744.eqvK_chain T K _ _ _ _ _ hTK A
    (Found.Pnp1738.win_congr c (pw 2 s) _ _ valsC (j + 1) hsk)
    (Found.Pnp1741.win_vals c (pw 2 s) _ valsC _ K (j + 1) hrd)
    (Found.Pnp1257.win_ok mw xw p b (pw 2 s) hsz hb c K j)

end Found.Pnp1751

#print axioms Found.Pnp1751.item_eqv
