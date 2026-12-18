/-
  T330 piece 1816. found/Pnp1816 -- a checked claim cell is the honest claim cell (route (a)-2,
  PNP_MAP note 91 progress 473, completeness step H9d1e19-1): a claim cell of width V + 1 that decodes
  (optB (fixC cell) = true, as the claim check okRC of Pnp1359 asks) and whose claim meets the
  last-toucher check LCk (Pnp1286) for a touch predicate p and bound n is exactly the honest claim
  cell clmB V (lastB p n) (Pnp1702): with the flag on the tail has V bits and its value is the last
  toucher (clm_last, Pnp1801), so it is bitsW V of it (bitsW_binV, Pnp1469); with the flag off fixC
  forces an all-false tail (allF), which with V bits is zsL V (zs_allF), and there is no toucher
  (clm_none) (clm_cell).

  zs_allF, clm_cell.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1801
import found.Pnp1702
import found.Pnp1359
import found.Pnp1469

namespace Found.Pnp1816

set_option autoImplicit false

open Found.Pnp774 (binV)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1385 (bitsW)
open Found.Pnp1471 (Cof)
open Found.Pnp1286 (LCk)
open Found.Pnp1349 (zsL)
open Found.Pnp1354 (allF)
open Found.Pnp1357 (fixC)
open Found.Pnp1702 (clmB)

theorem zs_allF : forall (V : Nat) (l : List Bool), l.length = V -> allF l = true -> l = zsL V
  | 0, [], _, _ => rfl
  | 0, _ :: _, h, _ => Nat.noConfusion h
  | _ + 1, [], h, _ => Nat.noConfusion h
  | V + 1, false :: l, h, ha => by
      show false :: l = false :: zsL V
      rw [zs_allF V l (Nat.succ.inj h) ha]
  | _ + 1, true :: _, _, ha => Bool.noConfusion ha

theorem clm_cell (xs : List (List Bool)) (k W V : Nat) (ps : Nat -> List Bool) (j r e : Nat)
    (p : Nat -> Bool) (n : Nat)
    (hf : Found.Pnp1359.optB (fixC (rdL xs k (binV (rA (ps (2 * r + e)) (bitsW W j))) (V + 1) [])) = true)
    (hl : forall w', LCk p n (Cof xs k W (V + 1) ps j r e).1 (Cof xs k W (V + 1) ps j r e).2 w') :
    rdL xs k (binV (rA (ps (2 * r + e)) (bitsW W j))) (V + 1) [] = clmB V (Found.Pnp692.lastB p n) := by
  have hlen := Found.Pnp1339.len_rdL xs k (binV (rA (ps (2 * r + e)) (bitsW W j))) (V + 1)
  revert hf hl hlen
  cases hc : rdL xs k (binV (rA (ps (2 * r + e)) (bitsW W j))) (V + 1) [] with
  | nil => intro _ _ hlen; exact Nat.noConfusion hlen
  | cons x l =>
    intro hf hl hlen
    have ll : l.length = V := Nat.succ.inj hlen
    cases x with
    | true =>
      rw [Found.Pnp1801.clm_last xs k W (V + 1) ps j r e l p n hc hl]
      show true :: l = true :: bitsW V (binV l)
      have t := Found.Pnp1469.bitsW_binV l
      rw [ll] at t
      rw [t]
    | false =>
      rw [Found.Pnp1801.clm_none xs k W (V + 1) ps j r e l p n hc hl]
      show false :: l = false :: zsL V
      have ha : allF l = true := by
        cases q : allF l with
        | true => rfl
        | false =>
          have hf' : Found.Pnp1359.optB (fixC (false :: l)) = true := hf
          rw [show fixC (false :: l) = none from by show (match allF l with | true => some [] | false => none) = none; rw [q]] at hf'
          exact Bool.noConfusion hf'
      rw [zs_allF V l ll ha]

end Found.Pnp1816

#print axioms Found.Pnp1816.zs_allF
#print axioms Found.Pnp1816.clm_cell
