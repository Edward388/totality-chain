/-
  T330 piece 1670. found/Pnp1670 -- the selector conditions on honest high chunk cells (route (a)-2,
  PNP_MAP note 91 progress 319, completeness step H6b): binary values of one length determine the
  list (binV_inj), so incB (Pnp1371) accepts lists of one length whose values differ by one
  (incB_comp). When the high chunk cells are bitsW Wh of the segment indices (values below 2^Wh), the
  segment facts of Pnp1669 become the hypotheses of the honest skip fields (Pnp1659): sel_first gives
  the selector bit of the first check; sel_second gives a selector bit of the second check or, when the
  source starts two segments below, the incB of skA; skA_comp: the honest skA accepts.

  binV_inj, incB_comp, sel_first, sel_second, skA_comp.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1665
import found.Pnp1385
import found.Pnp1412

namespace Found.Pnp1670

set_option autoImplicit false

open Found.Pnp774 (binV)
open Found.Pnp1179 (pw)
open Found.Pnp1352 (zB)
open Found.Pnp1371 (incB)
open Found.Pnp1372 (bitN)
open Found.Pnp1385 (bitsW binV_bitsW len_bitsW)
open Found.Pnp1665 (skA)

theorem binV_inj : forall (l m : List Bool), l.length = m.length -> binV l = binV m -> l = m
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => Nat.noConfusion h
  | _ :: _, [], h, _ => Nat.noConfusion h
  | false :: l, false :: m, h, v => congrArg (List.cons false) (binV_inj l m (Nat.succ.inj h) (Found.Pnp1378.dbl_inj _ _ v))
  | true :: l, true :: m, h, v => congrArg (List.cons true)
      (binV_inj l m (Nat.succ.inj h) (Found.Pnp1378.dbl_inj _ _ (Nat.succ.inj v)))
  | false :: l, true :: m, _, v => (Found.Pnp1378.odd_ne (binV m) (binV l) v.symm).elim
  | true :: l, false :: m, _, v => (Found.Pnp1378.odd_ne (binV l) (binV m) v).elim

theorem incB_comp : forall (l m : List Bool), m.length = l.length -> binV m = binV l + 1 -> incB l m = true
  | [], [], _, v => Nat.noConfusion v
  | [], _ :: _, h, _ => Nat.noConfusion h
  | _ :: _, [], h, _ => Nat.noConfusion h
  | true :: l, false :: m, h, v => by
    have v' : 2 * binV m = 2 * (binV l + 1) := v.trans (by show 2 * binV l + 1 + 1 = 2 * (binV l + 1); lib_nat)
    exact incB_comp l m (Nat.succ.inj h) (Found.Pnp1378.dbl_inj _ _ v')
  | true :: l, true :: m, _, v => by
    have v' : 2 * binV m + 1 = 2 * (binV l + 1) := v.trans (by show 2 * binV l + 1 + 1 = 2 * (binV l + 1); lib_nat)
    exact (Found.Pnp1378.odd_ne (binV m) (binV l + 1) v').elim
  | false :: l, true :: m, h, v => by
    have v' : 2 * binV m = 2 * binV l := Nat.succ.inj v
    have e := binV_inj m l (Nat.succ.inj h) (Found.Pnp1378.dbl_inj _ _ v')
    show Found.Pnp1353.eqB l m = true
    rw [e]; exact Found.Pnp1353.eqB_refl l
  | false :: l, false :: m, _, v => (Found.Pnp1378.odd_ne (binV l) (binV m) v.symm).elim

/-- The first selector on honest high chunk cells. -/
theorem sel_first (Wh v v' : Nat) (d : Bool) (hv : v < pw 2 Wh) (h : v' + bitN d = v) :
    (bitsW Wh v).length = (bitsW Wh v').length /\ binV (bitsW Wh v) = binV (bitsW Wh v') + bitN d := by
  have hv' : v' < pw 2 Wh := Nat.lt_of_le_of_lt (h ▸ Nat.le_add_right v' (bitN d)) hv
  refine ⟨(len_bitsW Wh v).trans (len_bitsW Wh v').symm, ?_⟩
  rw [binV_bitsW Wh v hv, binV_bitsW Wh v' hv']; exact h.symm

/-- The second selector, or the incB of skA, on honest high chunk cells. -/
theorem sel_second (Wh v v'' : Nat) (hv : v + 1 < pw 2 Wh)
    (h : v'' = v + 1 \/ v'' = v \/ v'' + 1 = v) :
    (Exists fun d => (bitsW Wh v'').length = (bitsW Wh v).length /\
      binV (bitsW Wh v'') = binV (bitsW Wh v) + bitN (!d)) \/
    incB (bitsW Wh v'') (bitsW Wh v) = true := by
  have hv0 : v < pw 2 Wh := Nat.lt_of_succ_lt hv
  have L : (bitsW Wh v'').length = (bitsW Wh v).length := (len_bitsW Wh v'').trans (len_bitsW Wh v).symm
  cases h with
  | inl e =>
    left; refine ⟨false, L, ?_⟩
    rw [e, binV_bitsW Wh (v + 1) hv, binV_bitsW Wh v hv0]; rfl
  | inr h =>
    cases h with
    | inl e =>
      left; refine ⟨true, L, ?_⟩
      rw [e, binV_bitsW Wh v hv0]; rfl
    | inr e =>
      right
      have hv'' : v'' < pw 2 Wh := Nat.lt_of_lt_of_le (e ▸ Nat.lt_succ_self v'') (Nat.le_of_lt hv0)
      apply incB_comp _ _ L.symm
      rw [binV_bitsW Wh v hv0, binV_bitsW Wh v'' hv'']; exact e.symm

/-- The honest skA accepts. -/
theorem skA_comp (u h0 hi low : List Bool) (j : Nat) (hc : incB hi h0 = true) :
    skA (true :: u) h0 hi low (zB (low.length + 1) ++ true :: zB j) = true := by
  show (incB hi h0 && Found.Pnp1403.pwzB (false :: low) (zB (low.length + 1) ++ true :: zB j)) = true
  rw [hc, show low.length + 1 = (false :: low).length from rfl, Found.Pnp1412.pwz_comp j (false :: low)]
  rfl

end Found.Pnp1670

#print axioms Found.Pnp1670.binV_inj
#print axioms Found.Pnp1670.incB_comp
#print axioms Found.Pnp1670.sel_first
#print axioms Found.Pnp1670.sel_second
#print axioms Found.Pnp1670.skA_comp
