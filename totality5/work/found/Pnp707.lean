/-
  T330 piece 707. found/Pnp707 -- the segment of a position, computed by structural recursion
  (route (a)-2, step (iii): the predecessor lists of the PPST block graph are computable).

  segI b beta counts up along beta: it steps to the next segment exactly when beta + 1 reaches its
  start. For b >= 1 it satisfies segI b beta * b <= beta < segI b beta * b + b (segI_spec), with no
  division (Nat division needs well-founded recursion). With Pnp705.two_segs the window of a block
  whose bottom is beta lies in the segments segI b beta and segI b beta + 1.
    * segI; segI_spec.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp705

namespace Found.Pnp707

/-- The segment of position beta (segments of b cells). -/
def segI (b : Nat) : Nat -> Nat
  | 0 => 0
  | beta + 1 => match Nat.ble ((segI b beta + 1) * b) (beta + 1) with
    | true => segI b beta + 1
    | false => segI b beta

theorem segI_spec (b : Nat) (hb : 1 <= b) : forall beta : Nat, segI b beta * b <= beta /\ beta < segI b beta * b + b
  | 0 => ⟨by rw [show segI b 0 = 0 from rfl, Nat.zero_mul]; exact Nat.le_refl 0,
      by rw [show segI b 0 = 0 from rfl, Nat.zero_mul, Nat.zero_add]; exact hb⟩
  | beta + 1 => by
    have ih := segI_spec b hb beta
    show (match Nat.ble ((segI b beta + 1) * b) (beta + 1) with
        | true => segI b beta + 1
        | false => segI b beta) * b <= beta + 1 /\
      beta + 1 < (match Nat.ble ((segI b beta + 1) * b) (beta + 1) with
        | true => segI b beta + 1
        | false => segI b beta) * b + b
    cases e : Nat.ble ((segI b beta + 1) * b) (beta + 1) with
    | true =>
      have h1 := Found.Pnp677.ble_le _ _ e
      refine ⟨h1, ?_⟩
      have h2 : beta + 1 <= segI b beta * b + b := Nat.succ_le_of_lt ih.2
      rw [Nat.succ_mul] at h1
      have e2 : beta + 1 = segI b beta * b + b := Nat.le_antisymm h2 h1
      rw [Nat.succ_mul, <- e2]
      exact Nat.lt_add_of_pos_right hb
    | false =>
      have h1 := Found.Pnp677.ble_lt _ _ e
      refine ⟨Nat.le_succ_of_le ih.1, ?_⟩
      rw [<- Nat.succ_mul]
      exact h1

end Found.Pnp707

#print axioms Found.Pnp707.segI_spec
