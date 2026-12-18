/-
  T330 piece 1683. found/Pnp1683 -- the honest readout fields of an item (route (a)-2, PNP_MAP note 91
  progress 332, completeness step H6o): after the block number, the pc and the 8 T record fields, an
  item holds two readout fields for each register r < T (oC, Pnp1362): field j of readout r is item
  field 2 + 8 T + 2 r + j (out_pos), read back from the item field list (out_read). coRd_place and
  okOC_place: when these fields are the honest offset and count (the hypotheses of coB_off / coB_on,
  Pnp1662, and of okOC_of, Pnp1663, stated on the field values), the readout checks coRd and okOC of
  register r pass.

  out_pos, out_read, coRd_place, okOC_place.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1596
import found.Pnp1662
import found.Pnp1663
import found.Pnp1437

namespace Found.Pnp1683

set_option autoImplicit false

open Found.Pnp774 (binV)
open Found.Pnp1179 (pw)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1317 (encC)
open Found.Pnp1318 (dropC)
open Found.Pnp1339 (fldA)
open Found.Pnp1346 (okCP)
open Found.Pnp1362 (oC)
open Found.Pnp1437 (itemP)
open Found.Pnp1596 (coRd)
open Found.Pnp1361 (okOC)
open Found.Pnp1359 (lstC)
open Found.Pnp1350 (ownO)

theorem out_pos (Q W T r j : Nat) : oC (itemP Q W + 8 * W * T) W r + j * W = Q + (2 + 8 * T + 2 * r + j) * W := by
  show Q + 1 * W + 1 * W + 8 * W * T + r * (2 * W) + j * W = Q + (2 + 8 * T + 2 * r + j) * W
  lib_nat

theorem out_read (xs : List (List Bool)) (k Q W T r j : Nat) (v : List Bool)
    (hr : rdL xs k (Q + (2 + 8 * T + 2 * r + j) * W) W [] = v) :
    fldA xs k (oC (itemP Q W + 8 * W * T) W r) W j = v := by
  show rdL xs k (oC (itemP Q W + 8 * W * T) W r + j * W) W [] = v
  rw [out_pos]; exact hr

/-- The honest readout fields pass the readout pre-check. -/
theorem coRd_place (xs : List (List Bool)) (k s W Q T : Nat) (Q0 Q1 Cl : Nat -> List Bool) (jv : List Bool) (r : Nat)
    (o f : List Bool)
    (h0 : rdL xs k (Q + (2 + 8 * T + 2 * r + 0) * W) W [] = o)
    (h1 : rdL xs k (Q + (2 + 8 * T + 2 * r + 1) * W) W [] = f)
    (hf : binV f = binV (rdL xs k (binV (rA (Q0 r) jv)) s []))
    (hc : forall u, rdL xs k (binV (rA (Cl r) jv)) W [] = false :: u \/
      Exists fun L => rdL xs k (binV (rA (Cl r) jv)) W [] = true :: L /\
        binV o + pw 2 s * binV (rdL xs k (binV (rA (Q1 r) L)) W []) = pw 2 s * binV (rdL xs k (binV (rA (Q1 r) jv)) W [])) :
    coRd xs k s W W (itemP Q W + 8 * W * T) Q0 Q1 Cl jv r = true := by
  show Found.Pnp1588.coB xs k s W (Q0 r) (Q1 r) (fldA xs k (oC (itemP Q W + 8 * W * T) W r) W 0)
    (fldA xs k (oC (itemP Q W + 8 * W * T) W r) W 1) jv (rdL xs k (binV (rA (Cl r) jv)) W []) = true
  rw [out_read xs k Q W T r 0 o h0, out_read xs k Q W T r 1 f h1]
  cases e : rdL xs k (binV (rA (Cl r) jv)) W [] with
  | nil =>
    cases hc [] with
    | inl h => rw [e] at h; exact nomatch h
    | inr h => obtain ⟨L, hL, _⟩ := h; rw [e] at hL; exact nomatch hL
  | cons b u =>
    cases b with
    | false => exact Found.Pnp1662.coB_off xs k s W _ _ o f jv u hf
    | true =>
      cases hc u with
      | inl h => rw [e] at h; exact Bool.noConfusion (List.cons.inj h).1
      | inr h =>
        obtain ⟨L, hL, ho⟩ := h
        rw [e] at hL
        have eL : u = L := (List.cons.inj hL).2
        rw [eL]
        exact Found.Pnp1662.coB_on xs k s W _ _ o f jv L hf ho

/-- The honest readout fields pass the readout check. -/
theorem okOC_place (xs : List (List Bool)) (k Q W T r : Nat) (psC ps jv u u0 : List Bool) (l0 lo : List (Option Bool))
    (o f : List Bool)
    (h0f : rdL xs k (Q + (2 + 8 * T + 2 * r + 0) * W) W [] = o)
    (h1f : rdL xs k (Q + (2 + 8 * T + 2 * r + 1) * W) W [] = f)
    (h0 : rdL xs k (binV (rA psC jv)) W [] = true :: u0) (e0 : lstC xs k W psC ps jv = encC l0)
    (eo : ownO xs k W ps jv = encC lo)
    (hc : okCP (binV f) (dropC (binV o) l0) lo u = true) :
    okOC xs k (oC (itemP Q W + 8 * W * T) W r) W W psC ps jv u = true := by
  apply Found.Pnp1663.okOC_of xs k _ W W psC ps jv u u0 l0 lo h0 e0 eo
  rw [out_read xs k Q W T r 0 o h0f, out_read xs k Q W T r 1 f h1f]
  exact hc

end Found.Pnp1683

#print axioms Found.Pnp1683.out_pos
#print axioms Found.Pnp1683.out_read
#print axioms Found.Pnp1683.coRd_place
#print axioms Found.Pnp1683.okOC_place
