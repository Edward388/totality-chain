/-
  T330 piece 739. found/Pnp739 -- reading the output bit off a fixed range of cells (route (a)-3,
  step (a3-2): the output wire of the circuit).

  The output of a register program is the top bit of register 16, which the track machine lays out
  from cell h + 1 upward with the top at cell h + |y|; that cell moves with |y|. topBit t a v p n is
  the OR over the cells j = p, ..., p + n - 1 of (track a present at j, absent at j + 1, value
  track v at j). If the register u is laid from cell p and track a is blank at cell p + n, topBit
  is the top bit of the register: the last bit of the laid list (top_ok). With u = rv y this is
  outBit y (lastO_rv), so one fixed formula of size O(n) reads the output.
    * topBit, lastO; lastO_app, lastO_rv, lay_none, top_ok, out_ok.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp47
import found.Owf4

namespace Found.Pnp739

open Found.Pnp43 (Tape)
open Found.Pnp47 (Lay)
open Found.Owf4 (outBit)

def topBit (t : Tape) (a v : Nat) : Nat -> Nat -> Bool
  | _, 0 => false
  | p, n + 1 => (t p a && !(t (p + 1) a) && t p v) || topBit t a v (p + 1) n

def lastO : List Bool -> Bool
  | [] => false
  | x :: [] => x
  | _ :: y :: l => lastO (y :: l)

theorem lastO_app (b : Bool) : forall l : List Bool, lastO (l ++ [b]) = b
  | [] => rfl
  | _ :: [] => rfl
  | _ :: y :: l => lastO_app b (y :: l)

theorem lastO_rv : forall y : List Bool, lastO (Found.Pnp52.rv y) = outBit y
  | [] => rfl
  | b :: l => lastO_app b (Found.Pnp52.rv l)

/-- With track a blank from p on, topBit is false. -/
theorem lay_none (t : Tape) (a v : Nat) : forall p n, (forall j, p <= j -> t j a = false) -> topBit t a v p n = false
  | _, 0, _ => rfl
  | p, n + 1, h => by
    show ((t p a && !(t (p + 1) a) && t p v) || topBit t a v (p + 1) n) = false
    rw [h p (Nat.le_refl p), lay_none t a v (p + 1) n (fun j hj => h j (Nat.le_trans (Nat.le_succ p) hj))]
    rfl

theorem top_ok (t : Tape) (a v : Nat) : forall (u : List Bool) (p n : Nat), Lay t a v p u -> t (p + n) a = false ->
    topBit t a v p n = lastO u
  | [], p, n, hl, _ => lay_none t a v p n hl
  | x :: xs, p, 0, hl, hz => by
    have q : t p a = true := hl.1
    rw [Nat.add_zero] at hz
    rw [hz] at q
    exact Bool.noConfusion q
  | x :: xs, p, n + 1, hl, hz => by
    have hz' : t (p + 1 + n) a = false := by rw [Found.Pnp47.shift]; exact hz
    have ih := top_ok t a v xs (p + 1) n hl.2.2 hz'
    show ((t p a && !(t (p + 1) a) && t p v) || topBit t a v (p + 1) n) = lastO (x :: xs)
    rw [ih, hl.1, hl.2.1]
    cases xs with
    | nil =>
      have q : t (p + 1) a = false := hl.2.2 (p + 1) (Nat.le_refl _)
      rw [q]
      cases x with
      | true => rfl
      | false => rfl
    | cons y ys =>
      have q : t (p + 1) a = true := hl.2.2.1
      rw [q]
      show (false || lastO (y :: ys)) = lastO (y :: ys)
      cases lastO (y :: ys) with
      | true => rfl
      | false => rfl

/-- The output bit of a register laid from cell p. -/
theorem out_ok (t : Tape) (a v p n : Nat) (y : List Bool) (hl : Lay t a v p (Found.Pnp52.rv y))
    (hz : t (p + n) a = false) : topBit t a v p n = outBit y := by
  rw [top_ok t a v _ p n hl hz, lastO_rv]

end Found.Pnp739

#print axioms Found.Pnp739.lastO_app
#print axioms Found.Pnp739.lastO_rv
#print axioms Found.Pnp739.lay_none
#print axioms Found.Pnp739.top_ok
#print axioms Found.Pnp739.out_ok
