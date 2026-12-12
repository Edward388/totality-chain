/-
  T330 piece 297. found/Pnp297 -- binary words are their own codes (route W, step W4c (2)).

  For the succinct tableau an index is read field by field: an L-bit field u stands for the number
  val u. The value of a word is below 2^|u| (val_lt), two words of one length with one value are
  equal (val_inj: parity gives the first bit, halving the rest), so the L-bit code of val u is u
  (bin_of). The word with all bits set has value 2^L - 1 (ones_val), the largest L-bit value.
    * dbl_ne_odd, half_eq, val_lt, val_inj, bin_of, ones, ones_len, ones_val.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp296

namespace Found.Pnp297

open Found.Pnp9 (pow2)
open Found.Owf295 (val)
open Found.Owf308 (binB binB_len binB_val)

theorem dbl_ne_odd : forall a b : Nat, a + a = b + b + 1 -> False
  | 0, 0, h => Nat.noConfusion h
  | a + 1, 0, h => by
    have h1 : a + 1 + a = 0 := Nat.succ.inj h
    rw [Nat.succ_add] at h1
    exact nomatch h1
  | 0, b + 1, h => Nat.noConfusion h
  | a + 1, b + 1, h => by
    have e : a + a + 2 = b + b + 1 + 2 := by
      have l : a + 1 + (a + 1) = a + a + 2 := by
        rw [Nat.add_succ, Nat.succ_add]
      have r : b + 1 + (b + 1) + 1 = b + b + 1 + 2 := by
        rw [Nat.add_succ (b + 1) b, Nat.succ_add b b]
      exact l.symm.trans (h.trans r)
    exact dbl_ne_odd a b (Nat.succ.inj (Nat.succ.inj e))

theorem half_eq : forall a b : Nat, a + a = b + b -> a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Nat.noConfusion h
  | _ + 1, 0, h => Nat.noConfusion h
  | a + 1, b + 1, h => by
    have l : a + 1 + (a + 1) = a + a + 1 + 1 := by rw [Nat.add_succ, Nat.succ_add]
    have r : b + 1 + (b + 1) = b + b + 1 + 1 := by rw [Nat.add_succ, Nat.succ_add]
    have e : a + a = b + b := Nat.succ.inj (Nat.succ.inj (l.symm.trans (h.trans r)))
    exact congrArg Nat.succ (half_eq a b e)

theorem val_lt (u : List Bool) : val u + 1 <= pow2 u.length := by
  have h := Found.Pnp272.cmpl_val u
  rw [← h, Nat.add_assoc]
  exact Nat.le_add_left _ _

theorem val_inj : forall u v : List Bool, u.length = v.length -> val u = val v -> u = v
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => Nat.noConfusion h
  | _ :: _, [], h, _ => Nat.noConfusion h
  | false :: u, false :: v, h, e => congrArg (List.cons false) (val_inj u v (Nat.succ.inj h) (half_eq _ _ e))
  | true :: u, true :: v, h, e => congrArg (List.cons true) (val_inj u v (Nat.succ.inj h) (half_eq _ _ (Nat.succ.inj e)))
  | false :: _, true :: _, _, e => False.elim (dbl_ne_odd _ _ e)
  | true :: _, false :: _, _, e => False.elim (dbl_ne_odd _ _ e.symm)

theorem bin_of (u : List Bool) : binB u.length (val u) = u :=
  val_inj _ _ (binB_len u.length (val u)) (binB_val u.length (val u) (val_lt u))

def ones : Nat -> List Bool
  | 0 => []
  | n + 1 => true :: ones n

theorem ones_len : forall n, (ones n).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (ones_len n)

theorem ones_val : forall n, val (ones n) + 1 = pow2 n
  | 0 => rfl
  | n + 1 => by
    show val (ones n) + val (ones n) + 1 + 1 = pow2 n + pow2 n
    rw [Nat.add_assoc, ← ones_val n]
    rw [Nat.add_assoc (val (ones n)) 1 (val (ones n) + 1), Nat.add_comm 1 (val (ones n) + 1)]
    rw [← Nat.add_assoc (val (ones n)) (val (ones n) + 1) 1, ← Nat.add_assoc (val (ones n)) (val (ones n)) 1]

end Found.Pnp297

#print axioms Found.Pnp297.dbl_ne_odd
#print axioms Found.Pnp297.half_eq
#print axioms Found.Pnp297.val_lt
#print axioms Found.Pnp297.val_inj
#print axioms Found.Pnp297.bin_of
#print axioms Found.Pnp297.ones_len
#print axioms Found.Pnp297.ones_val
