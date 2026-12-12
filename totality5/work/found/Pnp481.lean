/-
  T330 piece 481. found/Pnp481 -- bit lists as assignments (route W, algorithmic side: the counts
  of Pnp480 on bit lists against the consistency Cons of the switching algorithm).

  toF as reads the bit list as as an assignment (false beyond its end). The Boolean check consB v as
  of Pnp480 implies that toF as is consistent with the restriction get v (cons_of_consB), and
  conversely for bit lists of the length of v (consB_of_cons).
    * toF;
    * and_true', beqB_eq, beqB_refl, cons_of_consB, consB_of_cons.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp480
import found.Pnp365
import found.Pnp329

namespace Found.Pnp481

open Found.Pnp329 (Cons)
open Found.Pnp365 (get)
open Found.Pnp480 (beqB consB)

/-- A bit list as an assignment. -/
def toF : List Bool -> Nat -> Bool
  | [], _ => false
  | x :: _, 0 => x
  | _ :: as, n + 1 => toF as n

theorem and_true' : forall (p q : Bool), (p && q) = true -> p = true /\ q = true
  | true, true, _ => ⟨rfl, rfl⟩
  | true, false, h => nomatch h
  | false, _, h => nomatch h

theorem beqB_eq : forall (x b : Bool), beqB x b = true -> x = b
  | false, false, _ => rfl
  | false, true, h => nomatch h
  | true, false, h => nomatch h
  | true, true, _ => rfl

theorem beqB_refl : forall x : Bool, beqB x x = true
  | false => rfl
  | true => rfl

theorem cons_of_consB : forall (v : List (Option Bool)) (as : List Bool), consB v as = true -> Cons (toF as) (get v)
  | [], [], _ => fun _ _ h => nomatch h
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | none :: v, x :: as, h => fun w c hw => by
    cases w with
    | zero => exact nomatch hw
    | succ w => exact cons_of_consB v as h w c hw
  | some b :: v, x :: as, h => fun w c hw => by
    have h2 := and_true' _ _ h
    cases w with
    | zero =>
      have e : some b = some c := hw
      have e2 : b = c := Option.some.inj e
      show x = c
      rw [← e2]
      exact beqB_eq x b h2.1
    | succ w => exact cons_of_consB v as h2.2 w c hw

theorem consB_of_cons : forall (v : List (Option Bool)) (as : List Bool), as.length = v.length ->
    Cons (toF as) (get v) -> consB v as = true
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => nomatch h
  | _ :: _, [], h, _ => nomatch h
  | none :: v, x :: as, h, hc =>
    consB_of_cons v as (Nat.succ.inj h) (fun w c hw => hc (w + 1) c hw)
  | some b :: v, x :: as, h, hc => by
    have e : x = b := hc 0 b rfl
    show (beqB x b && consB v as) = true
    rw [e, beqB_refl b, consB_of_cons v as (Nat.succ.inj h) (fun w c hw => hc (w + 1) c hw)]
    try rfl

end Found.Pnp481

#print axioms Found.Pnp481.and_true'
#print axioms Found.Pnp481.beqB_eq
#print axioms Found.Pnp481.beqB_refl
#print axioms Found.Pnp481.cons_of_consB
#print axioms Found.Pnp481.consB_of_cons
