/-
  T330 piece 1439. found/Pnp1439 -- soundness of one listed item (route (a)-2, PNP_MAP note 91
  progress 93): the loop of Pnp1438 asks for a simulated configuration of each item (GoodItem). Take
  the decoded configuration cfgD of Pnp1433 built on a configuration wc: its registers below T are the
  decodes of the records by definition, and its pc is that of wc. gi_D: if the pc of wc is the value
  of the item's pc field, cfgD is a good item configuration. item_sound: if the records of the item
  were all accepted (allA, with the table slots K0 = psK and Hh = P1 as in blk_sound) and both claim
  entries of every record are in order (EntOk), then for the window configuration wc of the block
  (winCfg of Pnp746 on the skeleton table and the block value), the readout that the loop checked on
  the simulation of cfgD passes on the simulation of wc itself: cfgD and wc agree (eqv_D), so their
  runs agree (run_eqv of Pnp1262).

  gi_D, item_sound.
    * gi_D, item_sound.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1438
import found.Pnp1433
import found.Pnp1262
import found.Pnp1065

namespace Found.Pnp1439

open Found.Pnp20 (Cfg Eqv)
open Found.Pnp774 (IIns binV)
open Found.Pnp1179 (pw)
open Found.Pnp743 (Val)
open Found.Pnp1237 (irunW)
open Found.Pnp1262 (run_eqv)
open Found.Pnp1361 (okOC)
open Found.Pnp1362 (oC)
open Found.Pnp1387 (skH)
open Found.Pnp1415 (tbT)
open Found.Pnp1429 (EntOk)
open Found.Pnp1430 (decN fN)
open Found.Pnp1431 (allA)
open Found.Pnp1433 (cfgD eqv_D blk_sound)
open Found.Pnp1437 (itemP)
open Found.Pnp1438 (GoodItem)

theorem gi_D (xs : List (List Bool)) (k W T Q : Nat) (C0 C1 Ps : Nat -> List Bool) (wc : Cfg)
    (hpc : wc.pc = binV (fN xs k (Q + 1 * W) W 0)) :
    GoodItem xs k W T C0 C1 Ps (cfgD wc xs k (itemP Q W) W T C0 C1 Ps (fN xs k Q W 0)) Q := by
  refine ⟨fun r hr => ?_, hpc⟩
  show (bif Nat.blt r T then decN xs k (itemP Q W + 8 * W * r) W (C0 r) (C1 r) (Ps r) (fN xs k Q W 0) else wc.regs r) =
    decN xs k (itemP Q W + 8 * W * r) W (C0 r) (C1 r) (Ps r) (fN xs k Q W 0)
  have hb : Nat.blt r T = true := Found.Pnp1065.ble_t (r + 1) T hr
  rw [hb]; rfl

theorem item_sound (xs : List (List Bool)) (k : Nat) (psK : Nat -> List Bool) (s W K T : Nat) (hTK : T <= K) (hW : 1 <= W)
    (P1 P2 C0 C1 Ps : Nat -> List Bool)
    (hl1 : forall r, (P1 r).length = (psK r).length) (hl2 : forall r, (P2 r).length = (psK r).length)
    (hv1 : forall r, Found.Pnp676.val (P1 r) = Found.Pnp676.val (psK r) + s)
    (hv2 : forall r, Found.Pnp676.val (P2 r) = Found.Pnp676.val (psK r) + s + W)
    (Q : Nat) (c : Cfg) (vals : List Val) (hc : forall r, r < T -> c.regs r = []) (nk : Nat)
    (F0 F1 : Nat -> Bool) (L0 L1 : Nat -> List Bool) (U0 U1 : Nat -> Nat)
    (e0 : forall r, r < T -> EntOk xs k W s K psK vals nk (C0 r) (Ps r) (fN xs k Q W 0) r 0 (F0 r) (L0 r) (U0 r))
    (e1 : forall r, r < T -> EntOk xs k W s K psK vals nk (C1 r) (Ps r) (fN xs k Q W 0) r 1 (F1 r) (L1 r) (U1 r))
    (hacc : allA xs k s W (fN xs k Q W 0) (itemP Q W) C0 C1 Ps psK P1 P2 P1 T = true)
    (m b : Nat) (Pg : List IIns) (psO psG : Nat -> List Bool) (r : Nat)
    (hok : okOC xs k (oC (itemP Q W + 8 * W * T) W r) W W (psO r) (psG r) (fN xs k Q W 0)
      ((irunW m xs Pg b (cfgD (Found.Pnp746.winCfg c (pw 2 s) (skH s K (tbT xs k psK s W W)) vals (binV (fN xs k Q W 0)))
        xs k (itemP Q W) W T C0 C1 Ps (fN xs k Q W 0))).regs r) = true) :
    okOC xs k (oC (itemP Q W + 8 * W * T) W r) W W (psO r) (psG r) (fN xs k Q W 0)
      ((irunW m xs Pg b (Found.Pnp746.winCfg c (pw 2 s) (skH s K (tbT xs k psK s W W)) vals (binV (fN xs k Q W 0)))).regs r)
      = true := by
  have ev := eqv_D (Found.Pnp746.winCfg c (pw 2 s) (skH s K (tbT xs k psK s W W)) vals (binV (fN xs k Q W 0)))
    xs k (itemP Q W) W T C0 C1 Ps (fN xs k Q W 0)
    (blk_sound xs k psK s W K T hTK hW P1 P2 C0 C1 Ps hl1 hl2 hv1 hv2 (fN xs k Q W 0) (itemP Q W) c vals hc nk
      F0 F1 L0 L1 U0 U1 e0 e1 hacc)
  have er := (run_eqv m xs Pg b _ _ ev).2 r
  rw [<- er]; exact hok

end Found.Pnp1439

#print axioms Found.Pnp1439.gi_D
#print axioms Found.Pnp1439.item_sound
