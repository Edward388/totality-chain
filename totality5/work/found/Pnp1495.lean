/-
  T330 piece 1495. found/Pnp1495 -- padding of width zero is no padding (route (a)-2, PNP_MAP
  note 91 progress 122): the first and the third conjunct of Qc (Pnp1285) ask for an equality of
  values, not for an equality up to padding, so the chain needs the step from PadO/PadV
  (Pnp1475) to equality. A padded cell list of the same length as the one it pads is that list
  (padO_eq, by cancelling the length of the padding), two cell list families that pad each other
  register by register with the same lengths give the same gLL list (gLL_eq), and two values that
  agree up to padding with the same register lengths are equal (padV_eq).

  eq_add_zero, llist_ext, padO_eq, gLL_eq, padV_eq.
    * padO_eq, gLL_eq, padV_eq.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1494
import found.Pnp1347

namespace Found.Pnp1495

open Found.Pnp743 (Val nthLL gLL)
open Found.Pnp752 (gLL_congr)
open Found.Pnp1346 (appO nN)
open Found.Pnp1347 (len_appO len_nN)
open Found.Pnp1475 (PadO PadV)

/-- A summand that changes nothing is zero. -/
theorem eq_add_zero (b : Nat) : forall a : Nat, a = b + a -> b = 0
  | 0, h => h.symm
  | _ + 1, h => eq_add_zero b _ (Nat.succ.inj h)

/-- Appending no cells. -/
theorem app_nil : forall l : List (Option Bool), appO l (nN 0) = l
  | [] => rfl
  | c :: l => congrArg (List.cons c) (app_nil l)

/-- Two cell list families of the same length that agree entry by entry are equal. -/
theorem llist_ext : forall a b : List (List (Option Bool)), a.length = b.length ->
    (forall r, nthLL a r = nthLL b r) -> a = b
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => Nat.noConfusion h
  | _ :: _, [], h, _ => Nat.noConfusion h
  | x :: a, y :: b, h, hf => by
    have h0 : x = y := hf 0
    have ht : a = b := llist_ext a b (Nat.succ.inj h) (fun r => hf (r + 1))
    rw [h0, ht]

/-- A padded cell list of the same length as the list it pads is that list. -/
theorem padO_eq (l l' : List (Option Bool)) (h : PadO l l') (hl : l.length = l'.length) : l = l' := by
  obtain ⟨k', hk⟩ := h
  have q : l.length = l.length + k' := by
    have e : l'.length = l.length + k' := by rw [hk, len_appO l (nN k'), len_nN k']
    exact hl.trans e
  have hz : k' = 0 := eq_add_zero k' l.length (by rw [Nat.add_comm k' l.length]; exact q)
  rw [hk, hz, app_nil]

/-- Two cell list families that pad each other with the same lengths give the same list. -/
theorem gLL_eq (f g : Nat -> List (Option Bool)) (k : Nat)
    (h : forall r, r < k -> PadO (f r) (g r))
    (hl : forall r, r < k -> (f r).length = (g r).length) : gLL f k = gLL g k :=
  gLL_congr f g k (fun r hr => padO_eq (f r) (g r) (h r hr) (hl r hr))

/-- Two values that agree up to padding with the same register lengths are equal. -/
theorem padV_eq : forall v v' : Val, PadV v v' -> v.2.length = v'.2.length ->
    (forall r, (nthLL v.2 r).length = (nthLL v'.2 r).length) -> v = v'
  | (a, l), (b, l'), h, hlen, hl => by
    have e1 : a = b := h.1
    have e2 : l = l' := llist_ext l l' hlen (fun r => padO_eq _ _ (h.2 r) (hl r))
    rw [e1, e2]

end Found.Pnp1495

#print axioms Found.Pnp1495.eq_add_zero
#print axioms Found.Pnp1495.llist_ext
#print axioms Found.Pnp1495.padO_eq
#print axioms Found.Pnp1495.gLL_eq
#print axioms Found.Pnp1495.padV_eq
#print axioms Found.Pnp1495.app_nil
