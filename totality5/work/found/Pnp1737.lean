/-
  T330 piece 1737. found/Pnp1737 -- the rebuilt start of an accepted item (route (a)-2, PNP_MAP note 91
  progress 386, completeness step H6z-3b-1): the checker runs an item from cI wc (Pnp1528): the pc of
  the item's pc field and the registers below T decoded from the records. When the records were all
  accepted (allA) with every claim entry in order (EntOk), and the pc of the window configuration wc
  equals the item's pc field, cI wc agrees with wc on the pc and every register (cI_eqv: cfgD_cI of
  Pnp1529 and blk_sound with eqv_D of Pnp1433). So on the honest refutation the checker's start of an
  item is the window configuration rebuilt from the cells.

  cI_eqv.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1439
import found.Pnp1529

namespace Found.Pnp1737

set_option autoImplicit false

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

theorem cI_eqv (xs : List (List Bool)) (k : Nat) (psK : Nat -> List Bool) (s W K T : Nat) (hTK : T <= K) (hW : 1 <= W)
    (P1 P2 C0 C1 Ps : Nat -> List Bool)
    (hl1 : forall r, (P1 r).length = (psK r).length) (hl2 : forall r, (P2 r).length = (psK r).length)
    (hv1 : forall r, Found.Pnp676.val (P1 r) = Found.Pnp676.val (psK r) + s)
    (hv2 : forall r, Found.Pnp676.val (P2 r) = Found.Pnp676.val (psK r) + s + W)
    (Q : Nat) (c : Cfg) (vals : List Val) (hc : forall r, r < T -> c.regs r = []) (nk : Nat)
    (F0 F1 : Nat -> Bool) (L0 L1 : Nat -> List Bool) (U0 U1 : Nat -> Nat)
    (e0 : forall r, r < T -> EntOk xs k W s K psK vals nk (C0 r) (Ps r) (fN xs k Q W 0) r 0 (F0 r) (L0 r) (U0 r))
    (e1 : forall r, r < T -> EntOk xs k W s K psK vals nk (C1 r) (Ps r) (fN xs k Q W 0) r 1 (F1 r) (L1 r) (U1 r))
    (hacc : allA xs k s W (fN xs k Q W 0) (itemP Q W) C0 C1 Ps psK P1 P2 P1 T = true)
    (wc : Cfg) (hw : wc = Found.Pnp746.winCfg c (pw 2 s) (skH s K (tbT xs k psK s W W)) vals (binV (fN xs k Q W 0)))
    (hpc : wc.pc = binV (fN xs k (Q + 1 * W) W 0)) :
    Eqv (Found.Pnp1528.cI wc xs k Q W T C0 C1 Ps) wc := by
  rw [<- Found.Pnp1529.cfgD_cI wc xs k Q W T C0 C1 Ps hpc]
  rw [hw]
  exact eqv_D (Found.Pnp746.winCfg c (pw 2 s) (skH s K (tbT xs k psK s W W)) vals (binV (fN xs k Q W 0)))
    xs k (itemP Q W) W T C0 C1 Ps (fN xs k Q W 0)
    (blk_sound xs k psK s W K T hTK hW P1 P2 C0 C1 Ps hl1 hl2 hv1 hv2 (fN xs k Q W 0) (itemP Q W) c vals hc nk
      F0 F1 L0 L1 U0 U1 e0 e1 hacc)

end Found.Pnp1737

#print axioms Found.Pnp1737.cI_eqv
#print axioms Found.Pnp1737.gi_D
