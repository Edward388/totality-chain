/-
  T330 piece 1487. found/Pnp1487 -- the claim cells read by the record checks are well formed
  (route (a)-2, PNP_MAP note 91 progress 114): the answer allA of the records of a block contains, for
  every record r < T, the load check okRC of Pnp1359, whose first two conjuncts say that fixC of both
  claim cells (directions 0 and 1) succeeds. fix_acc reads this off; fix_item puts it in the form of
  the hypothesis hfix of Pnp1486.item_ent, with the claim pointers C0 r = Wps (2 r + 0) and
  C1 r = Wps (2 r + 1).

  optB_some, fix_acc, fix_item.
    * fix_acc, fix_item.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1486
import found.Pnp1433

namespace Found.Pnp1487

open Found.Pnp774 (binV)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1357 (fixC)
open Found.Pnp1359 (optB)
open Found.Pnp1431 (allA and_l and_r)
open Found.Pnp1433 (allA_at)

theorem optB_some : forall o : Option (List Bool), optB o = true -> Exists fun f => o = some f
  | some f, _ => ⟨f, rfl⟩
  | none, h => nomatch h

/-- Both claim cells of every record of an accepted block are well formed. -/
theorem fix_acc (xs : List (List Bool)) (k s W : Nat) (jv : List Bool) (P : Nat)
    (C0 C1 Ps K0 P1 P2 Hh : Nat -> List Bool) (T : Nat) (h : allA xs k s W jv P C0 C1 Ps K0 P1 P2 Hh T = true) :
    forall r, r < T -> (Exists fun f => fixC (rdL xs k (binV (rA (C0 r) jv)) W []) = some f) /\
      (Exists fun f => fixC (rdL xs k (binV (rA (C1 r) jv)) W []) = some f) := by
  intro r hr
  have ha := allA_at xs k s W jv P C0 C1 Ps K0 P1 P2 Hh T h r hr
  have ho := and_r _ _ ha
  have h12 := and_l _ _ (and_l _ _ ho)
  exact ⟨optB_some _ (and_l _ _ h12), optB_some _ (and_r _ _ h12)⟩

/-- The hypothesis hfix of Pnp1486.item_ent. -/
theorem fix_item (xs : List (List Bool)) (k s W : Nat) (jv : List Bool) (P : Nat) (Wps : Nat -> List Bool)
    (Ps K0 P1 P2 Hh : Nat -> List Bool) (T : Nat)
    (h : allA xs k s W jv P (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps K0 P1 P2 Hh T = true) :
    forall r, r < T -> forall dd, dd < 2 ->
      Exists fun f => fixC (rdL xs k (binV (rA (Wps (2 * r + dd)) jv)) W []) = some f := by
  intro r hr dd hd
  have hf := fix_acc xs k s W jv P _ _ Ps K0 P1 P2 Hh T h r hr
  cases dd with
  | zero => exact hf.1
  | succ d =>
    cases d with
    | zero => exact hf.2
    | succ e => exact absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hd)) (Nat.not_lt_zero e)

end Found.Pnp1487

#print axioms Found.Pnp1487.optB_some
#print axioms Found.Pnp1487.fix_acc
#print axioms Found.Pnp1487.fix_item
