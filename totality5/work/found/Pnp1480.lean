/-
  T330 piece 1480. found/Pnp1480 -- one item: passed readouts give the padding hypothesis (route
  (a)-2, PNP_MAP note 91 progress 110 (2)): when the readout of every register r < kk of the item with
  block field jv (width W, binV jv = j + 1) passes okOC on the run of the window configuration built
  from the predecessor values (what Pnp1439.item_sound gives), with the count fields and claimed source
  cells as in Pnp1365.out_F2, and the pc of the table value of j + 1 is the pc of that run, then the
  table value of node j + 1 (Pnp1479.tv, own cells under the slot bits Ps r of the readout) agrees with
  F2 at j + 1 up to padding (item_hW): the hypothesis hW of Pnp1476.pad_ind for this item.

  item_hW.
    * item_hW.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1479

namespace Found.Pnp1480

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns binV)
open Found.Pnp731 (nthC)
open Found.Pnp1237 (irunW)
open Found.Pnp1338 (decC)
open Found.Pnp1339 (fldA)
open Found.Pnp1346 (nN appO)
open Found.Pnp1350 (ownO)
open Found.Pnp1359 (lstC)
open Found.Pnp1361 (okOC)
open Found.Pnp743 (Val rdC)
open Found.Pnp740 (nthP)
open Found.Pnp707 (segI)
open Found.Pnp746 (winCfg)
open Found.Pnp752 (V2 mapFst)
open Found.Pnp1259 (outL)
open Found.Pnp1261 (F2)
open Found.Pnp1365 (out_F2)
open Found.Pnp1385 (bitsW)
open Found.Pnp1469 (bitsW_binV)
open Found.Pnp1475 (PadV)
open Found.Pnp1478 (f2_padV)
open Found.Pnp1479 (tv tvF)

theorem item_hW (xs : List (List Bool)) (kx W : Nat) (mw : Nat) (xw : List (List Bool)) (p : List IIns) (bb sz : Nat)
    (c : Cfg) (kk : Nat) (H : Nat -> List (Prod Nat Nat)) (vals : List V2) (j : Nat) (jv : List Bool)
    (hj : binV jv = j + 1) (hl : jv.length = W)
    (pos : Nat -> Nat) (psO Ps : Nat -> List Bool) (pcT : Nat -> Nat) (skT : Nat -> List (Prod Nat Nat))
    (hok : forall r, r < kk -> okOC xs kx (pos r) W W (psO r) (Ps r) jv
      ((irunW mw xw p bb (winCfg c sz H (mapFst vals) (binV jv))).regs r) = true)
    (hlo : forall r, r < kk -> segI sz (nthP (H (binV jv)) r).1 * sz + binV (fldA xs kx (pos r) W 1) = (nthP (H (binV jv)) r).1)
    (hsrc : forall r, r < kk -> forall e, e < binV (fldA xs kx (pos r) W 1) ->
      rdC c sz H (mapFst vals) (binV jv) r (segI sz (nthP (H (binV jv)) r).1 * sz + e) =
        nthC (decC (lstC xs kx W (psO r) (Ps r) jv)) (binV (fldA xs kx (pos r) W 0) + e))
    (hpc : (irunW mw xw p bb (winCfg c sz H (mapFst vals) (j + 1))).pc = pcT (j + 1)) :
    PadV (F2 mw xw p bb sz c kk H (j + 1) vals).1 (tv xs kx W kk Ps pcT skT (j + 1)).1 := by
  refine f2_padV mw xw p bb sz c kk H vals j (pcT (j + 1)) (tvF xs kx W Ps (j + 1)) hpc (fun r hr => ?_)
  obtain ⟨k', e⟩ := out_F2 xs kx (pos r) W W (psO r) (Ps r) jv mw xw p bb sz c H (mapFst vals) (binV jv) r
    (hok r hr) (hlo r hr) (hsrc r hr)
  refine ⟨k', ?_⟩
  show decC (ownO xs kx W (Ps r) (bitsW W (j + 1))) = _
  have b : bitsW W (j + 1) = jv := by
    have t := bitsW_binV jv
    rw [hl, hj] at t
    exact t
  rw [b, e, hj]

end Found.Pnp1480

#print axioms Found.Pnp1480.item_hW
