/-
  T330 piece 1573. found/Pnp1573 -- the source hypothesis of one item from the checks (route (a)-2,
  PNP_MAP note 91 progress 208, step (c3-b)): for an item at Q with block field jv = fN xs k Q 2h 0
  (binV jv = j + 1), item_entC (Pnp1489) gives the record condition EntOk of segment 0 of every
  register r < T, and the universal claim check gives LCk for the claim Cof (j + 1) r 0. With the first
  configuration empty on r < T, the count field of the readout of r compared equal (eqV) to the low
  bits of the skeleton cell (j + 1, r) (as in cnt_hlo, Pnp1562), and, when the claim is set, the sum
  compare of the source field with the high fields of the cells (u, r) and (j + 1, r) (as in hoff_tb,
  Pnp1569), every register r < T satisfies the source hypothesis hsrc of item_hW (Pnp1480)
  (item_hsrc; the register bound r < K of the skeleton is the hypothesis T <= K).

  item_hsrc.
    * item_hsrc.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1572
import found.Pnp1489
import found.Pnp1562
import found.Pnp1569

namespace Found.Pnp1573

open Found.Pnp20 (Cfg)
open Found.Pnp707 (segI)
open Found.Pnp740 (nthP)
open Found.Pnp731 (nthC)
open Found.Pnp743 (rdC)
open Found.Pnp752 (V2)
open Found.Pnp774 (binV)
open Found.Pnp1179 (pw)
open Found.Pnp1279 (CovW)
open Found.Pnp1286 (LCk)
open Found.Pnp1287 (prP tp)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1338 (decC)
open Found.Pnp1339 (fldA)
open Found.Pnp1354 (allF)
open Found.Pnp1357 (fixC)
open Found.Pnp1359 (lstC)
open Found.Pnp1387 (skH)
open Found.Pnp1415 (tbT cPos)
open Found.Pnp1430 (fN)
open Found.Pnp1471 (Cof)
open Found.Pnp1479 (tv)
open Found.Pnp1535 (eqV)

/-- The source hypothesis of one item from the record, claim, count and offset checks. -/
theorem item_hsrc (xs : List (List Bool)) (k h s K : Nat) (psK : Nat -> List Bool) (nk : Nat) (Ps : Nat -> List Bool)
    (pcT : Nat -> Nat) (skT : Nat -> List (Prod Nat Nat)) (d : V2) (J : Nat -> Bool) (w : List (Prod Nat V2))
    (hw : forall e, e ∈ w -> e.2 = tv xs k (2 * h) nk Ps pcT skT e.1)
    (kc : Nat) (Wps : Nat -> List Bool) (T : Nat) (hTc : T <= kc) (hTn : T <= nk) (hTK : T <= K) (Q j : Nat)
    (hj : binV (fN xs k Q (2 * h) 0) = j + 1) (hW : 1 <= 2 * h)
    (hcov : CovW (prP kc (Cof xs k (2 * h) (2 * h) Wps)) J w (j + 1))
    (hall : forall j r e w', r < kc -> e < 2 ->
      LCk (tp (pw 2 s) (skH s K (tbT xs k psK s (2 * h) (2 * h))) r e (j + 1)) (j + 1)
        (Cof xs k (2 * h) (2 * h) Wps (j + 1) r e).1 (Cof xs k (2 * h) (2 * h) Wps (j + 1) r e).2 w')
    (hfix : forall r, r < T -> forall dd, dd < 2 ->
      Exists fun f => fixC (rdL xs k (binV (rA (Wps (2 * r + dd)) (fN xs k Q (2 * h) 0))) (2 * h) []) = some f)
    (hza : forall r, r < T -> allF (rdL xs k (binV (rA (Ps r) [])) (2 * h) []) = true)
    (c : Cfg) (hc : forall r, r < T -> c.regs r = []) (pos : Nat -> Nat)
    (hcnt : forall r, r < T -> eqV (fldA xs k (pos r) (2 * h) 1) (rdL xs k (cPos psK (j + 1) r) s []) = true)
    (hoffc : forall r, r < T -> (Cof xs k (2 * h) (2 * h) Wps (j + 1) r 0).1 = true ->
      binV (fldA xs k (pos r) (2 * h) 0) +
          pw 2 s * binV (tbT xs k psK s (2 * h) (2 * h) (Cof xs k (2 * h) (2 * h) Wps (j + 1) r 0).2 r).2.1 =
        pw 2 s * binV (tbT xs k psK s (2 * h) (2 * h) (j + 1) r).2.1) :
    forall r, r < T -> forall e, e < binV (fldA xs k (pos r) (2 * h) 1) ->
      rdC c (pw 2 s) (skH s K (tbT xs k psK s (2 * h) (2 * h)))
          (Found.Pnp1486.iVals xs k h nk Ps pcT skT d J w kc Wps j) (binV (fN xs k Q (2 * h) 0)) r
          (segI (pw 2 s) (nthP (skH s K (tbT xs k psK s (2 * h) (2 * h)) (binV (fN xs k Q (2 * h) 0))) r).1 * pw 2 s + e) =
        nthC (decC (lstC xs k (2 * h) (Wps (2 * r + 0)) (Ps r) (fN xs k Q (2 * h) 0)))
          (binV (fldA xs k (pos r) (2 * h) 0) + e) := by
  intro r hr e he
  rw [hj]
  have E := Found.Pnp1489.item_entC xs k h s K psK nk Ps pcT skT d J w hw kc Wps T hTc hTn Q j hj hW hcov hall
    hfix hza r hr 0 (Nat.zero_lt_succ 1)
  have hck := fun w' => hall j r 0 w' (Nat.lt_of_lt_of_le hr hTc) (Nat.zero_lt_succ 1)
  have hle : binV (fldA xs k (pos r) (2 * h) 1) <= pw 2 s :=
    Found.Pnp1570.cnt_le _ s _ (Found.Pnp1339.len_rdL xs k _ s) (Found.Pnp1535.eqV_sound _ _ (hcnt r hr))
  have heb : e < pw 2 s := Nat.lt_of_lt_of_le he hle
  have hb := Found.Pnp1537.pw_pos s
  cases hf : (Cof xs k (2 * h) (2 * h) Wps (j + 1) r 0).1 with
  | true =>
    obtain ⟨pc, f, hrn, hv, k', hk⟩ := E.on hf
    have hoff := Found.Pnp1569.hoff_tb xs k psK s (2 * h) K (j + 1) (Cof xs k (2 * h) (2 * h) Wps (j + 1) r 0).2 r
      (binV (fldA xs k (pos r) (2 * h) 0)) (Nat.lt_of_lt_of_le hr hTK)
      (Found.Pnp1339.len_rdL xs k _ s) (Found.Pnp1339.len_rdL xs k _ s) (hoffc r hr hf)
    exact Found.Pnp1567.hsrc_ent c (pw 2 s) hb _ _ xs k (2 * h) nk _ _ _ _ f pc j r _ _ e k' hrn heb
      (fun w' => hf ▸ hck w') hv (hf ▸ E.cell) hk hoff
  | false =>
    obtain ⟨h', m, hW', hL, hz⟩ := E.off hf
    have hcell := hf ▸ E.cell
    rw [hL] at hcell
    exact Found.Pnp1568.hsrc_off c (pw 2 s) hb _ _ xs k (2 * h) _ _ _ j r _ e m h' _ heb (fun w' => hf ▸ hck w')
      hcell hW' hz (by rw [hc r hr]; exact Found.Pnp1571.cell_nil _)

end Found.Pnp1573

#print axioms Found.Pnp1573.item_hsrc
