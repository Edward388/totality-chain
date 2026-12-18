/-
  T330 piece 1426. found/Pnp1426 -- completeness of the window check by values (route (a)-2, step
  (viii), PNP_MAP note 91 progress 85): for the honest witness the window check accepts. pwz_val:
  pwzB l m holds as soon as binV m = 2^|l| (the shape follows from the value). skZ0_comp / skZ1_comp:
  with the flag on, the high parts differing by the selector bit (same length) and the skip field of the
  honest shape, the skip checks accept (with the flag off they accept anyway). cntZ_comp: the four
  value conditions of the window give cntZ. winZ_comp joins them, the second skip part passed by its
  check (or_skz), by a zero second count (or_zero, Pnp1664) or by the check for a source two segments
  below (skA, Pnp1665)).

  pwz_val, skZ0_comp, skZ1_comp, cntZ_comp, winZ_comp.
    * pwz_val, cntZ_comp, winZ_comp.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1425

namespace Found.Pnp1426

open Found.Pnp774 (binV)
open Found.Pnp1179 (pw)
open Found.Pnp1352 (zB)
open Found.Pnp1354 (allF)
open Found.Pnp1302 (addL binV_addL)
open Found.Pnp1372 (selB bitN)
open Found.Pnp1402 (eqzB eqzB_comp)
open Found.Pnp1403 (pwzB)
open Found.Pnp1405 (cntZ)
open Found.Pnp1408 (skZ0)
open Found.Pnp1409 (skZ1)
open Found.Pnp1410 (winZ)

theorem pwz_val : forall (l m : List Bool), binV m = pw 2 l.length -> pwzB l m = true
  | [], [], h => nomatch h
  | [], false :: m, h => by
    have h1 : 2 * binV m = 2 * 0 + 1 := h
    exact (Found.Pnp1378.odd_ne 0 (binV m) h1.symm).elim
  | [], true :: m, h => by
    have h1 : 2 * binV m + 1 = 2 * 0 + 1 := h
    have h0 : binV m = 0 := Found.Pnp1378.dbl_inj _ _ (Nat.succ.inj h1)
    show (Found.Pnp1397.bitEq true true && allF m) = true
    rw [Found.Pnp1356.val_allF m h0]; rfl
  | b :: l, [], h => by
    have p : 0 < pw 2 (b :: l).length := Found.Pnp1373.pw_pos _
    rw [<- h] at p; exact absurd p (Nat.lt_irrefl 0)
  | _ :: l, true :: m, h => (Found.Pnp1378.odd_ne (binV m) (pw 2 l.length) h).elim
  | _ :: l, false :: m, h => pwz_val l m (Found.Pnp1378.dbl_inj _ _ h)

theorem skZ0_comp (rf : List Bool) (d : Bool) (rd h0 hi low : List Bool) (j : Nat) (hl : hi.length = h0.length)
    (hv : binV hi = binV h0 + bitN d) : skZ0 (true :: rf) (d :: rd) h0 hi low (low ++ d :: zB j) = true := by
  show (selB d h0 hi && Found.Pnp1403.sufzB low (low ++ d :: zB j) (d :: rd)) = true
  rw [Found.Pnp1378.selB_comp d h0 hi hl hv, Found.Pnp1412.sufz_comp d rd j low]; rfl

theorem skZ1_comp (rf : List Bool) (d : Bool) (rd hi hi1 low : List Bool) (j : Nat) (hl : hi1.length = hi.length)
    (hv : binV hi1 = binV hi + bitN (!d)) :
    skZ1 (true :: rf) (d :: rd) hi hi1 low (zB low.length ++ d :: zB j) = true := by
  show (selB (!d) hi hi1 && Found.Pnp1403.zszB low (zB low.length ++ d :: zB j) (d :: rd)) = true
  rw [Found.Pnp1378.selB_comp (!d) hi hi1 hl hv, Found.Pnp1412.zsz_comp d rd j low]; rfl

theorem orT : forall (a b : Bool), a = true \/ b = true -> (a || b) = true
  | true, _, _ => rfl
  | false, true, _ => rfl
  | false, false, h => by cases h with | inl h => exact h | inr h => exact h

theorem cntZ_comp (low n1 n2 g g3 lb : List Bool) (h1 : binV n1 + binV n2 = binV lb)
    (h2 : binV low + binV n1 + binV g = pw 2 low.length) (h3 : binV n2 = 0 \/ binV g = 0)
    (h4 : binV n2 + binV g3 = pw 2 low.length) : cntZ low n1 n2 g g3 lb = true := by
  have a1 : eqzB (addL false n1 n2) lb = true := eqzB_comp _ _ (by rw [binV_addL]; exact h1)
  have a2 : pwzB low (addL false (addL false low n1) g) = true := pwz_val _ _ (by rw [binV_addL, binV_addL]; exact h2)
  have a3 : (allF n2 || allF g) = true := orT _ _ (by
    cases h3 with
    | inl h => exact Or.inl (Found.Pnp1356.val_allF n2 h)
    | inr h => exact Or.inr (Found.Pnp1356.val_allF g h))
  have a4 : pwzB low (addL false n2 g3) = true := pwz_val _ _ (by rw [binV_addL]; exact h4)
  show (eqzB (addL false n1 n2) lb && pwzB low (addL false (addL false low n1) g) && (allF n2 || allF g) &&
    pwzB low (addL false n2 g3)) = true
  rw [a1, a2, a3, a4]; rfl

theorem winZ_comp (F0 D0 F1 D1 low hi hi0 hi1 k0 k1 n1 n2 g g3 lb : List Bool)
    (s0 : skZ0 F0 D0 hi0 hi low k0 = true) (s1 : (allF n2 || skZ1 F1 D1 hi hi1 low k1 || Found.Pnp1665.skA F1 hi hi1 low k1) = true)
    (c : cntZ low n1 n2 g g3 lb = true) :
    winZ F0 D0 F1 D1 low hi hi0 hi1 k0 k1 n1 n2 g g3 lb = true := by
  show (skZ0 F0 D0 hi0 hi low k0 && (allF n2 || skZ1 F1 D1 hi hi1 low k1 || Found.Pnp1665.skA F1 hi hi1 low k1) &&
    cntZ low n1 n2 g g3 lb) = true
  rw [s0, s1, c]; rfl

/-- The second skip part passes when its check passes. -/
theorem or_skz (a b : Bool) (h : b = true) : (a || b) = true := by
  rw [h]; cases a <;> rfl

/-- The second skip part passes when the second count is zero. -/
theorem or_zero (a b : Bool) (h : a = true) : (a || b) = true := by
  rw [h]; rfl

end Found.Pnp1426

#print axioms Found.Pnp1426.pwz_val
#print axioms Found.Pnp1426.skZ0_comp
#print axioms Found.Pnp1426.skZ1_comp
#print axioms Found.Pnp1426.orT
#print axioms Found.Pnp1426.cntZ_comp
#print axioms Found.Pnp1426.winZ_comp
#print axioms Found.Pnp1426.or_skz
#print axioms Found.Pnp1426.or_zero
