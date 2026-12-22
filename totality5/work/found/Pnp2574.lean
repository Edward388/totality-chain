/-
  T330 piece 2574. found/Pnp2574 -- W53 attack (d), step D6c: the restriction exists.
  If Q + (d+1) = 2F, the free list has length f + r <= F with f > d, and Q^r |Ts| < (2F)^r, then r greedy steps
  (Pnp2571.iter_cons) leave no live long term, so there is a consistent restriction rho and a distinct free list
  Fr' of length f inside the old one such that, at every base point agreeing with rho, the cube derivative of the
  XOR of subcube indicators along Fr' vanishes (restr_exists).
    * cntL_le, zero_of_lt, restr_exists.
  CIC dependence: none.
-/
import found.Pnp2573
namespace Found.Pnp2574
set_option autoImplicit false
open Found.Pnp2567 (Tm)
open Found.Pnp2565 (cd ND xorL)
open Found.Pnp2568 (cntL)
open Found.Pnp2571 (Disj Cons iter_cons)
open Found.Pnp2572 (ind)
open Found.Pnp2573 (cd_none base base_agree)

theorem cntL_le (d : Nat) (rho : List (Nat × Bool)) (Fr : List Nat) : forall Ts : List Tm, cntL d rho Fr Ts ≤ Ts.length
  | [] => Nat.le_refl _
  | T :: Ts => by
    show cond (Found.Pnp2568.longB d rho Fr T) 1 0 + cntL d rho Fr Ts ≤ Ts.length + 1
    rw [Nat.add_comm]
    apply Nat.add_le_add (cntL_le d rho Fr Ts)
    cases Found.Pnp2568.longB d rho Fr T with
    | true => exact Nat.le_refl _
    | false => exact Nat.zero_le _

theorem zero_of_lt (A B c : Nat) (h1 : A * c ≤ B) (h2 : B < A) : c = 0 := by
  cases c with
  | zero => rfl
  | succ c =>
    have : A ≤ A * (c + 1) := by
      rw [Nat.mul_succ]; exact Nat.le_add_left _ _
    exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans this h1) h2) (Nat.lt_irrefl _)

/-- **The restriction exists.** -/
theorem restr_exists (d Q F f r : Nat) (hQ : Q + (d + 1) = 2 * F) (Ts : List Tm) (Fr : List Nat) (hnd : ND Fr)
    (hl : Fr.length = f + r) (hF : Fr.length ≤ F) (hdf : d < f) (hs : Q ^ r * Ts.length < (2 * F) ^ r) :
    exists (rho : List (Nat × Bool)) (Fr' : List Nat), Fr'.length = f /\ ND Fr' /\
      (forall i, List.Mem i Fr' -> List.Mem i Fr) /\ Cons rho /\ Disj rho Fr' /\
      forall z : Nat -> Bool, cd Fr' (xorL (Ts.map ind)) (base rho z) = false := by
  obtain ⟨rho, Fr', h1, h2, h3, h4, h5, h6⟩ := iter_cons d Q F hQ Ts f r Fr [] hnd hl hF
    (fun _ _ m => nomatch m) (fun _ m => nomatch m)
  have h0 : cntL d rho Fr' Ts = 0 :=
    zero_of_lt _ _ _ (Nat.le_trans h6 (Nat.mul_le_mul_left _ (cntL_le d [] Fr Ts))) hs
  refine ⟨rho, Fr', h1, h2, h3, h4, h5, fun z => ?_⟩
  exact cd_none d rho Fr' h2 (by rw [h1]; exact hdf) h5 (base rho z) (base_agree rho h4 z) Ts h0

end Found.Pnp2574

#print axioms Found.Pnp2574.cntL_le
#print axioms Found.Pnp2574.zero_of_lt
#print axioms Found.Pnp2574.restr_exists
