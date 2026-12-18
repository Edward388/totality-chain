/-
  T330 piece 1757. found/Pnp1757 -- the honest skeleton table gives the true skeleton (route (a)-2,
  PNP_MAP note 91 progress 406, completeness step H6z-11a): the skeleton list of a block is built
  register by register (skL, Pnp740), so two builders that agree below K build the same list
  (skL_congr). The checker's skeleton of block w, skH s K (tbT ..) w (Pnp1387, Pnp1415), takes the
  window start of register r as binV low + 2^s binV high and the top length as binV of the third cell.
  On the honest node layout these cells are skLo, skHi of the window start beta and bitsW W of the top
  length (hv1, hv2, hv3 of Pnp1708); when the window start is below 2^(s + W) (sk_dec, Pnp1703) and the
  top length below 2^W, the checker's skeleton is the true skeleton skT (Pnp1254) (sk_tab).

  skL_congr, top_len, sk_tab.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1708
import found.Pnp1316
import found.Pnp746
import found.Pnp1254

namespace Found.Pnp1757

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns binV)
open Found.Pnp1179 (pw)
open Found.Pnp1244 (St)
open Found.Pnp1249 (beta)
open Found.Pnp1289 (rdL)
open Found.Pnp1385 (bitsW)
open Found.Pnp1703 (skLo skHi)
open Found.Pnp740 (skL)
open Found.Pnp671 (top bot)

theorem skL_congr (f g : Nat -> Prod Nat Nat) : forall k, (forall r, r < k -> f r = g r) -> skL f k = skL g k
  | 0, _ => rfl
  | k + 1, h => by
    show skL f k ++ [f k] = skL g k ++ [g k]
    rw [skL_congr f g k (fun r hr => h r (Nat.lt_succ_of_lt hr)), h k (Nat.lt_succ_self k)]

theorem top_len (sz : Nat) (u : List Bool) : u.length - (bot sz u).length = (top sz u).length := by
  rw [Found.Pnp746.len_tb sz u, Nat.add_comm]
  exact Found.Pnp1316.add_sub_l _ _

theorem sk_tab (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b s W K : Nat) (c : Cfg)
    (xs : List (List Bool)) (k : Nat) (psK : Nat -> List Bool) (w : Nat)
    (r1 : forall r, r < K -> rdL xs k (Found.Pnp1415.cPos psK w r) s [] = Found.Pnp1708.hv1 mw xw p b s W c r w)
    (r2 : forall r, r < K -> rdL xs k (Found.Pnp1415.cPos psK w r + s) W [] = Found.Pnp1708.hv2 mw xw p b s W c r w)
    (r3 : forall r, r < K -> rdL xs k (Found.Pnp1415.cPos psK w r + s + W) W [] = Found.Pnp1708.hv3 mw xw p b s W c r w)
    (hlo : forall r, r < K -> beta mw xw p b (pw 2 s) c r w < pw 2 (s + W))
    (htp : forall r, r < K -> (top (pw 2 s) ((St mw xw p b c w).regs r)).length < pw 2 W) :
    Found.Pnp1387.skH s K (Found.Pnp1415.tbT xs k psK s W W) w = Found.Pnp1254.skT mw xw p b (pw 2 s) c K w := by
  apply skL_congr
  intro r hr
  show (binV (rdL xs k (Found.Pnp1415.cPos psK w r) s []) + pw 2 s * binV (rdL xs k (Found.Pnp1415.cPos psK w r + s) W []),
      binV (rdL xs k (Found.Pnp1415.cPos psK w r + s + W) W [])) =
    (beta mw xw p b (pw 2 s) c r w, (top (pw 2 s) ((St mw xw p b c w).regs r)).length)
  rw [r1 r hr, r2 r hr, r3 r hr]
  show (binV (skLo s W (beta mw xw p b (pw 2 s) c r w)) + pw 2 s * binV (skHi s W (beta mw xw p b (pw 2 s) c r w)),
      binV (bitsW W (((St mw xw p b c w).regs r).length - beta mw xw p b (pw 2 s) c r w))) = _
  rw [<- Found.Pnp1703.sk_dec s W _ (hlo r hr)]
  show (_, binV (bitsW W (((St mw xw p b c w).regs r).length - (bot (pw 2 s) ((St mw xw p b c w).regs r)).length))) = _
  rw [top_len, Found.Pnp1385.binV_bitsW W _ (htp r hr)]

end Found.Pnp1757

#print axioms Found.Pnp1757.skL_congr
#print axioms Found.Pnp1757.top_len
#print axioms Found.Pnp1757.sk_tab
