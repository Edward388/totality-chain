/-
  T330 piece 3599. found/Pnp3599 -- H67 route (i), step 8f-7e (path P6): membership in a tensor power is a test.
  tens S l lists the concatenations of l strings of S (Pnp2650). If membership in S is the test memS on strings of
  length n, membership in tens S l is the test memT: split off n bits, test them, recurse (inT_mem, mem_inT). With
  Pnp3598 this makes membership in the padded code sets (dumL of CdB) a Boolean test, as needed for the approximate
  counter as an exists-forall statement.
    * memT, inT_mem, mem_inT (with take_app', drop_app', InL_prod_of of Pnp2671 and InL_prod of Pnp2650).
  CIC dependence: none.
-/
import found.Pnp2650
import found.Pnp3598
import found.Pnp2671
namespace Found.Pnp3599
set_option autoImplicit false
open Found.Pnp8 (InL)
open Found.Pnp2650 (preL prodL tens)

/-- the membership test of tens S l from a test of S on blocks of n bits. -/
def memT (n : Nat) (memS : List Bool -> Bool) : Nat -> List Bool -> Bool
  | 0, w => Nat.beq w.length 0
  | l + 1, w => memS (List.take n w) && memT n memS l (List.drop n w)

theorem inT_mem (n : Nat) (S : List (List Bool)) (memS : List Bool -> Bool)
    (hS : forall x, InL x S -> x.length = n /\ memS x = true) :
    forall (l : Nat) (w : List Bool), InL w (tens S l) -> memT n memS l w = true
  | 0, w, Or.inl e => by rw [e]; rfl
  | 0, _, Or.inr h => nomatch h
  | l + 1, w, h => match Found.Pnp2650.InL_prod w (tens S l) S h with
    | ⟨x, hx, v, hv, e⟩ => by
      have hn := (hS x hx).1
      show (memS (List.take n w) && memT n memS l (List.drop n w)) = true
      have t1 : List.take n (x ++ v) = x := by rw [← hn]; exact Found.Pnp2671.take_app' x v
      have t2 : List.drop n (x ++ v) = v := by rw [← hn]; exact Found.Pnp2671.drop_app' x v
      rw [e, t1, t2, (hS x hx).2, inT_mem n S memS hS l v hv]
      rfl

theorem mem_inT (n : Nat) (S : List (List Bool)) (memS : List Bool -> Bool)
    (hS : forall x, memS x = true -> x.length = n -> InL x S) (hlen : forall x, memS x = true -> x.length = n) :
    forall (l : Nat) (w : List Bool), memT n memS l w = true -> InL w (tens S l)
  | 0, w, h => by
    have e : w = [] := by
      cases w with
      | nil => rfl
      | cons _ _ => exact Bool.noConfusion h
    rw [e]; exact Or.inl rfl
  | l + 1, w, h => by
    have h1 : memS (List.take n w) = true := by
      cases e : memS (List.take n w) with
      | true => rfl
      | false =>
        have h' : memT n memS (l + 1) w = false := by
          show (memS (List.take n w) && _) = false
          rw [e]; rfl
        rw [h'] at h; exact Bool.noConfusion h
    have h2 : memT n memS l (List.drop n w) = true := by
      cases e : memT n memS l (List.drop n w) with
      | true => rfl
      | false =>
        have h' : memT n memS (l + 1) w = false := by
          show (memS (List.take n w) && memT n memS l (List.drop n w)) = false
          rw [e]; cases memS (List.take n w) <;> rfl
        rw [h'] at h; exact Bool.noConfusion h
    have hw : w = List.take n w ++ List.drop n w := (List.take_append_drop n w).symm
    rw [hw]
    exact Found.Pnp2671.InL_prod_of _ _ (tens S l) (mem_inT n S memS hS hlen l _ h2) S (hS _ h1 (hlen _ h1))

end Found.Pnp3599

#print axioms Found.Pnp3599.inT_mem
#print axioms Found.Pnp3599.mem_inT
