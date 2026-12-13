/-
  T330 piece 1429. found/Pnp1429 -- soundness of one record (route (a)-2, step (viii), PNP_MAP note
  91 progress 87): when the window record check of Pnp1428 accepts (wAcc), with the skeleton decoded
  from the tape table and the claim entries of window segments 0 and 1 of block jv meaning the last
  touchers (clm, the universal checks of Pnp1288), with the node values of the claimed nodes as in
  hl_entry (Pnp1369), the decode the load of Pnp1428 leaves in register r is the register r of the
  window configuration (rec_sound). The lists read through the claim table are the source lists padded
  (hl_entry); the window check then gives the register (winrec_sound, Pnp1425). Here the window check
  reads its claim entries with the same slot bits psC0, psC1 and the same node number jv as the load,
  its own cell with psK r and the high chunks with ps1).

  EntOk; rec_sound.
    * EntOk; rec_sound.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1428
import found.Pnp1425
import found.Pnp1369

namespace Found.Pnp1429

open Found.Pnp20 (Cfg)
open Found.Pnp774 (binV)
open Found.Pnp1179 (pw)
open Found.Pnp743 (Val v0 gLL)
open Found.Pnp741 (nthA)
open Found.Pnp1289 (rdL rb)
open Found.Pnp1294 (rA)
open Found.Pnp1318 (dropC decL)
open Found.Pnp1338 (decC)
open Found.Pnp1346 (nN appO)
open Found.Pnp1350 (ownO)
open Found.Pnp1352 (zB)
open Found.Pnp1320 (srcV srcL)
open Found.Pnp1357 (fixC)
open Found.Pnp1359 (lstC)
open Found.Pnp1286 (clm)
open Found.Pnp1387 (skH)
open Found.Pnp1415 (tbT)
open Found.Pnp1424 (fW)
open Found.Pnp1428 (wAcc)

/-- The claim entry conditions of one window segment. -/
structure EntOk (xs : List (List Bool)) (k W s K : Nat) (psK : Nat -> List Bool) (vals : List Val) (nk : Nat)
    (psC ps jv : List Bool) (r d : Nat) (fl : Bool) (L : List Bool) (u : Nat) : Prop where
  cell : rdL xs k (binV (rA psC jv)) W [] = fl :: L
  cl : clm fl u = srcV (pw 2 s) (skH s K (tbT xs k psK s W W)) (binV jv) r d
  nd : forall f, fixC (fl :: L) = some f -> fl = true -> binV f = u
  on : fl = true -> Exists fun pc => Exists fun f : Nat -> List (Option Bool) => r < nk /\
    nthA v0 vals (r + r + d + 1) = (pc, gLL f nk) /\
    Exists fun k' => decC (ownO xs k W ps L) = appO (f r) (nN k')
  off : fl = false -> Exists fun h => Exists fun m => W = 2 * h /\ L = zB m /\
    forall i, i < 2 * h -> rb xs k (binV (rA ps []) + i) = false

theorem rec_sound (xs : List (List Bool)) (k : Nat) (psK : Nat -> List Bool) (s W K r : Nat) (hr : r < K) (hW : 1 <= W)
    (ps1 ps2 : List Bool) (hl1 : ps1.length = (psK r).length) (hl2 : ps2.length = (psK r).length)
    (hv1 : Found.Pnp676.val ps1 = Found.Pnp676.val (psK r) + s)
    (hv2 : Found.Pnp676.val ps2 = Found.Pnp676.val (psK r) + s + W)
    (jv l psC0 psC1 ps : List Bool) (c : Cfg) (vals : List Val) (hc : c.regs r = []) (nk : Nat)
    (fl0 fl1 : Bool) (L0 L1 : List Bool) (u0 u1 : Nat)
    (e0 : EntOk xs k W s K psK vals nk psC0 ps jv r 0 fl0 L0 u0)
    (e1 : EntOk xs k W s K psK vals nk psC1 ps jv r 1 fl1 L1 u1)
    (hacc : wAcc xs k s W jv l (psK r) ps1 ps2 psC0 psC1 ps1 = true) :
    rA (decL (binV (fW xs k l W 3)) (dropC (binV (fW xs k l W 2)) (decC (lstC xs k W psC1 ps jv))))
        (rA (decL (binV (fW xs k l W 1)) (dropC (binV (fW xs k l W 0)) (decC (lstC xs k W psC0 ps jv)))) []) =
      (Found.Pnp746.winCfg c (pw 2 s) (skH s K (tbT xs k psK s W W)) vals (binV jv)).regs r := by
  obtain ⟨j0, hj0⟩ := Found.Pnp1369.hl_entry xs k W psC0 ps jv (pw 2 s) (skH s K (tbT xs k psK s W W)) vals (binV jv)
    r 0 nk fl0 L0 u0 e0.cell e0.cl e0.on e0.off
  obtain ⟨j1, hj1⟩ := Found.Pnp1369.hl_entry xs k W psC1 ps jv (pw 2 s) (skH s K (tbT xs k psK s W W)) vals (binV jv)
    r 1 nk fl1 L1 u1 e1.cell e1.cl e1.on e1.off
  unfold wAcc at hacc
  rw [e0.cell, e1.cell] at hacc
  cases hf0 : fixC (fl0 :: L0) with
  | none =>
    cases hf1 : fixC (fl1 :: L1) with
    | none => rw [hf0, hf1] at hacc; exact Bool.noConfusion hacc
    | some _ => rw [hf0, hf1] at hacc; exact Bool.noConfusion hacc
  | some f0 =>
    cases hf1 : fixC (fl1 :: L1) with
    | none => rw [hf0, hf1] at hacc; exact Bool.noConfusion hacc
    | some f1 =>
      rw [hf0, hf1] at hacc
      exact Found.Pnp1425.winrec_sound xs k psK s W K r hr hW ps1 ps2 hl1 hl2 hv1 hv2 jv l c vals hc fl0 fl1 L0 L1 f0 f1
        u0 u1 (e0.nd f0 hf0) (e1.nd f1 hf1) e0.cl e1.cl hacc _ _ j0 j1 hj0 hj1

end Found.Pnp1429

#print axioms Found.Pnp1429.rec_sound
