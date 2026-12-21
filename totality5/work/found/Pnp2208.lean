/-
  T330 piece 2208. found/Pnp2208 -- the padded language (4th cell, attack (A): the quasi-polynomial
  version by padding).

  padL g L reads its input as zs r ++ true :: x (Pnp1044 padF, unpad) and accepts when the padding
  length r is g |x| and L accepts x. On a padded input it is L (padL_pad); on a written input with the
  wrong padding length it rejects (padL_wrong). The padded length is |x| + g |x| + 1 (len_padF), so a
  search over the instances of length |x| that costs about 2^{polylog |x|} is polynomial in the
  padded length when g |x| = 2^{(lg |x|)^c}.
    * padL, padL_pad, padL_wrong, padL_of, padL_len.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1044

namespace Found.Pnp2208

set_option autoImplicit false

open Found.Pnp1044 (padF unpad unpad_pad len_padF)

/-- The padded language: padding length r must be g of the instance length. -/
def padL (g : Nat -> Nat) (L : List Bool -> Bool) (q : List Bool) : Bool :=
  Nat.beq (unpad q).1 (g (unpad q).2.length) && L (unpad q).2

theorem beq_self (n : Nat) : Nat.beq n n = true := by
  induction n with
  | zero => rfl
  | succ k ih => exact ih

theorem padL_pad (g : Nat -> Nat) (L : List Bool -> Bool) (x : List Bool) :
    padL g L (padF x (g x.length)) = L x := by
  unfold padL
  rw [unpad_pad, beq_self]
  rfl

theorem padL_wrong (g : Nat -> Nat) (L : List Bool -> Bool) (x : List Bool) (r : Nat)
    (h : Nat.beq r (g x.length) = false) : padL g L (padF x r) = false := by
  unfold padL
  rw [unpad_pad]
  show (Nat.beq r (g x.length) && L x) = false
  rw [h]
  rfl

/-- An accepted input is a padded instance of L. -/
theorem padL_of (g : Nat -> Nat) (L : List Bool -> Bool) (q : List Bool) (h : padL g L q = true) :
    L (unpad q).2 = true :=
  match hb : Nat.beq (unpad q).1 (g (unpad q).2.length), hl : L (unpad q).2 with
  | _, true => rfl
  | true, false => by
      have h' := h
      unfold padL at h'
      rw [hb, hl] at h'
      exact Bool.noConfusion h'
  | false, false => by
      have h' := h
      unfold padL at h'
      rw [hb] at h'
      exact Bool.noConfusion h'

theorem padL_len (g : Nat -> Nat) (x : List Bool) :
    (padF x (g x.length)).length = x.length + g x.length + 1 := len_padF x (g x.length)

end Found.Pnp2208

#print axioms Found.Pnp2208.padL
#print axioms Found.Pnp2208.beq_self
#print axioms Found.Pnp2208.padL_pad
#print axioms Found.Pnp2208.padL_wrong
#print axioms Found.Pnp2208.padL_of
#print axioms Found.Pnp2208.padL_len
