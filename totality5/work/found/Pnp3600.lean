/-
  T330 piece 3600. found/Pnp3600 -- H67 route (i), step 8f-7f (path P6): membership in the padded sets is a test.
  dumL S l n (Pnp2654) is the tagged tensor power of S plus one dummy string false :: zs (l n). If membership in S is
  the test memS on blocks of n bits (as for the code sets, Pnp3598), membership in dumL S l n is the test memD: a
  leading true followed by a member of the tensor power (memT, Pnp3599), or the dummy (inD_mem, mem_inD). So the sets
  SxC the counter counts (Pnp2809) have a Boolean membership test.
    * tag_inL, memD, inD_mem, mem_inD.
  CIC dependence: none.
-/
import found.Pnp3599
import found.Pnp2654
namespace Found.Pnp3600
set_option autoImplicit false
open Found.Pnp8 (InL)
open Found.Pnp2654 (tagT dumL zs)
open Found.Pnp3599 (memT)
open Found.Owf1 (beqL)

theorem tag_inL (z : List Bool) : forall L : List (List Bool), InL z L -> InL (true :: z) (tagT L)
  | _ :: _, Or.inl e => Or.inl (by rw [e])
  | _ :: L, Or.inr h => Or.inr (tag_inL z L h)

/-- the membership test of the padded set dumL S l n. -/
def memD (n l : Nat) (memS : List Bool -> Bool) : List Bool -> Bool
  | [] => false
  | true :: z => memT n memS l z
  | false :: z => beqL z (zs (l * n))

theorem inD_mem (n l : Nat) (S : List (List Bool)) (memS : List Bool -> Bool)
    (hS : forall x, InL x S -> x.length = n /\ memS x = true) (w : List Bool)
    (h : InL w (dumL S l n)) : memD n l memS w = true := by
  cases Found.Pnp8.InL_app_inv w [false :: zs (l * n)] (tagT (Found.Pnp2650.tens S l)) h with
  | inl h1 =>
    match Found.Pnp2654.InL_tag w _ h1 with
    | ⟨z, hz, e⟩ => rw [e]; exact Found.Pnp3599.inT_mem n S memS hS l z hz
  | inr h2 =>
    cases h2 with
    | inl e => rw [e]; exact Found.Owf2.beqL_refl _
    | inr h3 => exact nomatch h3

theorem mem_inD (n l : Nat) (S : List (List Bool)) (memS : List Bool -> Bool)
    (hS : forall x, memS x = true -> x.length = n -> InL x S) (hlen : forall x, memS x = true -> x.length = n) :
    forall w : List Bool, memD n l memS w = true -> InL w (dumL S l n)
  | [], h => Bool.noConfusion h
  | true :: z, h => Found.Pnp8.InL_app_l _ _ _ (tag_inL z _ (Found.Pnp3599.mem_inT n S memS hS hlen l z h))
  | false :: z, h => by
    have e : z = zs (l * n) := Found.Owf2.beqL_eq z _ h
    rw [e]
    exact Found.Pnp8.InL_app_r _ [false :: zs (l * n)] (tagT (Found.Pnp2650.tens S l)) (Or.inl rfl)

end Found.Pnp3600

#print axioms Found.Pnp3600.tag_inL
#print axioms Found.Pnp3600.inD_mem
#print axioms Found.Pnp3600.mem_inD
