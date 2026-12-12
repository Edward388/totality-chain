/-
  T330 piece 476. found/Pnp476 -- for a fixed star set every assignment has exactly one value of the
  fixed places (route W, algorithmic side: Impagliazzo, Matthews and Paturi 2012, Lemma 3.3: the
  restrictions with a fixed star set partition the assignments).

  bsOf u a reads the values of the assignment a at the fixed places (unmarks) of the mask u, in
  order. The restriction fill u (bsOf u a) agrees with a (cons_bsOf); it has as many bits as
  unmarks (len_bsOf); and any bits bs with as many entries as unmarks whose restriction agrees with
  a are these (bsOf_unique).
    * bsOf;
    * get_cons, len_bsOf, cons_bsOf_at, cons_bsOf, bsOf_unique_at, bsOf_unique.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp471
import found.Pnp329
import found.Pnp365

namespace Found.Pnp476

open Found.Pnp329 (Cons)
open Found.Pnp365 (get)
open Found.Pnp471 (fill nf)

/-- The values of a at the unmarks of u, starting at place i. -/
def bsOf : List Bool -> Nat -> (Nat -> Bool) -> List Bool
  | [], _, _ => []
  | true :: u, i, a => bsOf u (i + 1) a
  | false :: u, i, a => a i :: bsOf u (i + 1) a

theorem get_cons (x : Option Bool) (v : List (Option Bool)) (w : Nat) : get (x :: v) (w + 1) = get v w := rfl

theorem len_bsOf (a : Nat -> Bool) : forall (u : List Bool) (i : Nat), (bsOf u i a).length = nf u
  | [], _ => rfl
  | true :: u, i => len_bsOf a u (i + 1)
  | false :: u, i => congrArg Nat.succ (len_bsOf a u (i + 1))

theorem cons_bsOf_at (a : Nat -> Bool) : forall (u : List Bool) (i w : Nat) (b : Bool),
    get (fill u (bsOf u i a)) w = some b -> a (i + w) = b
  | [], _, _, _, h => nomatch h
  | true :: u, i, 0, _, h => nomatch h
  | true :: u, i, w + 1, b, h => by
    have r := cons_bsOf_at a u (i + 1) w b h
    rw [Nat.add_right_comm i 1 w] at r
    exact r
  | false :: u, i, 0, b, h => by
    have e : some (a i) = some b := h
    exact Option.some.inj e
  | false :: u, i, w + 1, b, h => by
    have r := cons_bsOf_at a u (i + 1) w b h
    rw [Nat.add_right_comm i 1 w] at r
    exact r

theorem cons_bsOf (a : Nat -> Bool) (u : List Bool) : Cons a (get (fill u (bsOf u 0 a))) := fun w b h => by
  have r := cons_bsOf_at a u 0 w b h
  rw [Nat.zero_add] at r
  exact r

theorem bsOf_unique_at (a : Nat -> Bool) : forall (u bs : List Bool) (i : Nat), bs.length = nf u ->
    (forall w b, get (fill u bs) w = some b -> a (i + w) = b) -> bs = bsOf u i a
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, h, _ => by cases h
  | true :: u, bs, i, h, hc => by
    have hc' : forall w b, get (fill u bs) w = some b -> a (i + 1 + w) = b := fun w b hw => by
      have r := hc (w + 1) b hw
      rw [Nat.add_right_comm i 1 w]
      exact r
    exact bsOf_unique_at a u bs (i + 1) h hc'
  | false :: _, [], _, h, _ => by cases h
  | false :: u, c :: bs, i, h, hc => by
    have h0 : a i = c := hc 0 c rfl
    have hc' : forall w b, get (fill u bs) w = some b -> a (i + 1 + w) = b := fun w b hw => by
      have r := hc (w + 1) b hw
      rw [Nat.add_right_comm i 1 w]
      exact r
    show c :: bs = a i :: bsOf u (i + 1) a
    rw [h0, bsOf_unique_at a u bs (i + 1) (Nat.succ.inj h) hc']

/-- The only bits whose restriction agrees with a. -/
theorem bsOf_unique (a : Nat -> Bool) (u bs : List Bool) (h : bs.length = nf u)
    (hc : Cons a (get (fill u bs))) : bs = bsOf u 0 a :=
  bsOf_unique_at a u bs 0 h (fun w b hw => by rw [Nat.zero_add]; exact hc w b hw)

end Found.Pnp476

#print axioms Found.Pnp476.get_cons
#print axioms Found.Pnp476.len_bsOf
#print axioms Found.Pnp476.cons_bsOf_at
#print axioms Found.Pnp476.cons_bsOf
#print axioms Found.Pnp476.bsOf_unique_at
#print axioms Found.Pnp476.bsOf_unique
