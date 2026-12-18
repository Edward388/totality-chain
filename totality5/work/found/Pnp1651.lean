/-
  T330 piece 1651. found/Pnp1651 -- strings written from a bit function and what the reader reads
  back (route (a)-2, PNP_MAP note 91 progress 294, completeness step H2): mkF f i n is the string of
  the n bits f i, f (i + 1), ..., f (i + n - 1); its bit at j < n is f (i + j) (bitAt_mkF). rdF is the
  bit reader rdL (Pnp1289) with the bit function in place of the string: when string k of xs has the
  bit f p at every position p < n (in particular when it is mkF f 0 n, strAt_mkF), every read of w
  bits from pos with pos + w <= n returns rdF f pos w acc (rdL_of). So the cells an honest witness
  must carry are fixed by choosing f.

  mkF, rdF; bitAt_mkF, rb_of, rdL_of.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1289

namespace Found.Pnp1651

set_option autoImplicit false

open Found.Pnp774 (bitAt strAt)
open Found.Pnp1289 (rdL rb)

/-- The string of the n bits f i, ..., f (i + n - 1). -/
def mkF (f : Nat -> Bool) : Nat -> Nat -> List Bool
  | _, 0 => []
  | i, n + 1 => f i :: mkF f (i + 1) n

/-- The reader rdL with a bit function in place of the string. -/
def rdF (f : Nat -> Bool) : Nat -> Nat -> List Bool -> List Bool
  | _, 0, acc => acc
  | pos, w + 1, acc => rdF f (pos + 1) w (f pos :: acc)

theorem succ_add' (i j : Nat) : i + (j + 1) = (i + 1) + j := by
  rw [Nat.add_succ, Nat.succ_add]

theorem bitAt_mkF (f : Nat -> Bool) : forall (n i j : Nat), j < n -> bitAt (mkF f i n) j = some (f (i + j))
  | 0, _, j, h => absurd h (Nat.not_lt_zero j)
  | _ + 1, i, 0, _ => rfl
  | n + 1, i, j + 1, h => by
    show bitAt (mkF f (i + 1) n) j = some (f (i + (j + 1)))
    rw [succ_add' i j]
    exact bitAt_mkF f n (i + 1) j (Nat.lt_of_succ_lt_succ h)

/-- A position bit given by f is read as f. -/
theorem rb_of (xs : List (List Bool)) (k : Nat) (f : Nat -> Bool) (p : Nat) (h : strAt xs k p = some (f p)) :
    rb xs k p = f p := by
  show (match strAt xs k p with
    | none => false
    | some false => false
    | some true => true) = f p
  rw [h]
  cases f p with
  | false => rfl
  | true => rfl

theorem le_of_succ_add {pos w n : Nat} (h : pos + (w + 1) <= n) : pos + 1 + w <= n := by
  rw [<- succ_add' pos w]; exact h

/-- A read inside the written part gives rdF. -/
theorem rdL_of (xs : List (List Bool)) (k : Nat) (f : Nat -> Bool) (n : Nat)
    (hs : forall p, p < n -> strAt xs k p = some (f p)) :
    forall (w pos : Nat) (acc : List Bool), pos + w <= n -> rdL xs k pos w acc = rdF f pos w acc
  | 0, _, _, _ => rfl
  | w + 1, pos, acc, h => by
    show rdL xs k (pos + 1) w (rb xs k pos :: acc) = rdF f (pos + 1) w (f pos :: acc)
    rw [rb_of xs k f pos (hs pos (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_right pos w)) h))]
    exact rdL_of xs k f n hs w (pos + 1) (f pos :: acc) (le_of_succ_add h)

/-- String k of xs written as mkF f 0 n has the bit f p at every p < n. -/
theorem strAt_mkF (f : Nat -> Bool) (n : Nat) :
    forall (xs : List (List Bool)) (k : Nat), (forall p, strAt xs k p = bitAt (mkF f 0 n) p) ->
    forall p, p < n -> strAt xs k p = some (f p) := fun _ _ hx p hp => by
  rw [hx p, bitAt_mkF f n 0 p hp, Nat.zero_add]

end Found.Pnp1651

#print axioms Found.Pnp1651.bitAt_mkF
#print axioms Found.Pnp1651.rb_of
#print axioms Found.Pnp1651.rdL_of
#print axioms Found.Pnp1651.strAt_mkF
#print axioms Found.Pnp1651.succ_add'
#print axioms Found.Pnp1651.le_of_succ_add
