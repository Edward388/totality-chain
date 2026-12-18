/-
  T330 piece 1662. found/Pnp1662 -- the readout pre-check on honest cells (route (a)-2, PNP_MAP note
  91 progress 309, completeness step H5c-1): eqV (Pnp1535) accepts equal values (eqV_comp, the
  converse of eqV_sound). The pre-check coB (Pnp1588) of a register accepts when the count field has
  the value of the count cell, and either the claim cell has its flag off, or its flag is on with
  node L and the offset field o satisfies binV o + 2^s v_L = 2^s v_p for the high chunks v_L, v_p of
  the two nodes (coB_off, coB_on).

  zF_comp, eqV_comp, coB_off, coB_on.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1588
import found.Pnp1578

namespace Found.Pnp1662

set_option autoImplicit false

open Found.Pnp774 (binV)
open Found.Pnp1179 (pw)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1302 (addL binV_addL)
open Found.Pnp1352 (zB)
open Found.Pnp1535 (zF eqV)
open Found.Pnp1588 (offB coB)

theorem zF_comp : forall l : List Bool, binV l = 0 -> zF l = true
  | [], _ => rfl
  | false :: l, h => zF_comp l (Found.Pnp1378.dbl_inj _ 0 h)
  | true :: l, h => (Found.Pnp1378.odd_ne (binV l) 0 (h.trans (Nat.mul_zero 2).symm)).elim

theorem eqV_comp : forall l m : List Bool, binV l = binV m -> eqV l m = true
  | [], m, h => zF_comp m h.symm
  | false :: l, [], h => zF_comp l (Found.Pnp1378.dbl_inj _ 0 h)
  | true :: l, [], h => (Found.Pnp1378.odd_ne (binV l) 0 (h.trans (Nat.mul_zero 2).symm)).elim
  | false :: l, false :: m, h => eqV_comp l m (Found.Pnp1378.dbl_inj _ _ h)
  | false :: l, true :: m, h => (Found.Pnp1378.odd_ne (binV m) (binV l) h.symm).elim
  | true :: l, false :: m, h => (Found.Pnp1378.odd_ne (binV l) (binV m) h).elim
  | true :: l, true :: m, h => eqV_comp l m (Found.Pnp1378.dbl_inj _ _ (Nat.succ.inj h))

theorem coB_off (xs : List (List Bool)) (k s W : Nat) (P0r P1r o f p u : List Bool)
    (hf : binV f = binV (rdL xs k (binV (rA P0r p)) s [])) :
    coB xs k s W P0r P1r o f p (false :: u) = true := by
  show (eqV f (rdL xs k (binV (rA P0r p)) s []) && true) = true
  rw [eqV_comp _ _ hf]
  rfl

theorem coB_on (xs : List (List Bool)) (k s W : Nat) (P0r P1r o f p L : List Bool)
    (hf : binV f = binV (rdL xs k (binV (rA P0r p)) s []))
    (ho : binV o + pw 2 s * binV (rdL xs k (binV (rA P1r L)) W []) = pw 2 s * binV (rdL xs k (binV (rA P1r p)) W [])) :
    coB xs k s W P0r P1r o f p (true :: L) = true := by
  show (eqV f (rdL xs k (binV (rA P0r p)) s []) &&
    Found.Pnp1402.eqzB (addL false o (zB s ++ rdL xs k (binV (rA P1r L)) W [])) (zB s ++ rdL xs k (binV (rA P1r p)) W [])) = true
  rw [eqV_comp _ _ hf]
  have e : binV (addL false o (zB s ++ rdL xs k (binV (rA P1r L)) W [])) = binV (zB s ++ rdL xs k (binV (rA P1r p)) W []) := by
    rw [binV_addL, Found.Pnp1578.shl_val, Found.Pnp1578.shl_val]
    exact (Nat.add_zero _).trans ho
  rw [Found.Pnp1402.eqzB_comp _ _ e]
  rfl

end Found.Pnp1662

#print axioms Found.Pnp1662.zF_comp
#print axioms Found.Pnp1662.eqV_comp
#print axioms Found.Pnp1662.coB_off
#print axioms Found.Pnp1662.coB_on
