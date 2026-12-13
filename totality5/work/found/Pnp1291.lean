/-
  T330 piece 1291. found/Pnp1291 -- the list a field read leaves (route (a)-2, step (viii), part
  (b2): reading w bits from pos on pushes them in order, so the register holds rdS pos w = the bits at
  pos + w - 1, ..., pos (the last bit read on top) before the old contents (rdL_rdS). A pointer stored
  most significant bit first therefore reads as its binary value with the least significant bit on
  top, which is the form of an index register of the indexed machine (binV). rdS is also additive:
  reading a + w bits is reading w bits after a (rdS_add).

  rdS; e_pw, rdS_snoc, rdL_rdS, len_rdS, rdS_add.
    * rdS; rdL_rdS, len_rdS, rdS_add.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1290

namespace Found.Pnp1291

open Found.Pnp1289 (rb rdL)

/-- The bits at pos + w - 1, ..., pos. -/
def rdS (xs : List (List Bool)) (k pos : Nat) : Nat -> List Bool
  | 0 => []
  | w + 1 => rb xs k (pos + w) :: rdS xs k pos w

theorem e_pw (pos w : Nat) : pos + 1 + w = pos + (w + 1) := by
  rw [Nat.add_assoc, Nat.add_comm 1 w]

theorem rdS_snoc (xs : List (List Bool)) (k : Nat) : forall (w pos : Nat) (acc : List Bool),
    rdS xs k (pos + 1) w ++ (rb xs k pos :: acc) = rdS xs k pos (w + 1) ++ acc
  | 0, _, _ => rfl
  | w + 1, pos, acc => by
    show rb xs k (pos + 1 + w) :: (rdS xs k (pos + 1) w ++ (rb xs k pos :: acc)) =
      rb xs k (pos + (w + 1)) :: (rdS xs k pos (w + 1) ++ acc)
    rw [rdS_snoc xs k w pos acc, e_pw]

theorem rdL_rdS (xs : List (List Bool)) (k : Nat) : forall (w pos : Nat) (acc : List Bool),
    rdL xs k pos w acc = rdS xs k pos w ++ acc
  | 0, _, _ => rfl
  | w + 1, pos, acc => by
    show rdL xs k (pos + 1) w (rb xs k pos :: acc) = _
    rw [rdL_rdS xs k w (pos + 1) _, rdS_snoc]

theorem len_rdS (xs : List (List Bool)) (k pos : Nat) : forall w, (rdS xs k pos w).length = w
  | 0 => rfl
  | w + 1 => congrArg Nat.succ (len_rdS xs k pos w)

theorem rdS_add (xs : List (List Bool)) (k pos a : Nat) : forall w,
    rdS xs k pos (a + w) = rdS xs k (pos + a) w ++ rdS xs k pos a
  | 0 => rfl
  | w + 1 => by
    show rb xs k (pos + (a + w)) :: rdS xs k pos (a + w) = rb xs k (pos + a + w) :: (rdS xs k (pos + a) w ++ rdS xs k pos a)
    rw [rdS_add xs k pos a w, Nat.add_assoc]

end Found.Pnp1291

#print axioms Found.Pnp1291.e_pw
#print axioms Found.Pnp1291.rdS_snoc
#print axioms Found.Pnp1291.rdL_rdS
#print axioms Found.Pnp1291.len_rdS
#print axioms Found.Pnp1291.rdS_add
