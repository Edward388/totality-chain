/-
  T330 piece 580. found/Pnp580 -- rewriting answers on the same variables (route W, algorithmic
  side: tools for the decoder of rounds, q5 of the IMP-style tree).

  Whether w is written by an update list depends only on its variables (onL_fsts). Writing beta on
  top of pi, both on the same variables, is writing beta (updL_over). Two update lists on disjoint
  variables commute (updL_swap). The round decoder recovers a state with the canonical answers pi
  of a round and must replace them by the path answers beta while the later codes stay.
    * onL_fsts, onL_in, updL_over, updL_swap.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp579

namespace Found.Pnp580

open Found.Pnp344 (updL)
open Found.Pnp351 (updL_out)
open Found.Pnp359 (onL onL_false onL_true updL_in)
open Found.Pnp364 (fsts)

theorem onL_fsts (w : Nat) : forall p q : List (Nat × Bool), fsts p = fsts q -> onL w p = onL w q
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | x :: p, y :: q, h => by
    have h1 : x.1 = y.1 := congrArg (fun l => l.headD 0) h
    have h2 : fsts p = fsts q := congrArg List.tail h
    show (Nat.beq w x.1 || onL w p) = (Nat.beq w y.1 || onL w q)
    rw [h1, onL_fsts w p q h2]

theorem onL_in (w : Nat) (q : List (Nat × Bool)) (x : Nat × Bool) (hx : x ∈ q) (e : x.1 = w) : onL w q = true := by
  rw [<- e]
  exact Found.Pnp364.onL_mem q x hx

/-- beta written over pi on the same variables is beta. -/
theorem updL_over (r : Nat -> Option Bool) (pi beta : List (Nat × Bool)) (h : fsts pi = fsts beta) :
    forall w, updL (updL r pi) beta w = updL r beta w := by
  intro w
  cases e : onL w beta with
  | true => exact updL_in w beta _ _ e
  | false =>
    have e' : onL w pi = false := by rw [onL_fsts w pi beta h]; exact e
    rw [updL_out w beta _ (onL_false w beta e), updL_out w beta r (onL_false w beta e),
      updL_out w pi r (onL_false w pi e')]

/-- Update lists on disjoint variables commute. -/
theorem updL_swap (c : Nat -> Option Bool) (q beta : List (Nat × Bool))
    (hd : forall x, x ∈ q -> onL x.1 beta = false) :
    forall w, updL (updL c q) beta w = updL (updL c beta) q w := by
  intro w
  cases e : onL w beta with
  | true =>
    have eq : onL w q = false := by
      cases e2 : onL w q with
      | false => rfl
      | true =>
        obtain ⟨x, hx, ex⟩ := onL_true w q e2
        have h1 := hd x hx
        rw [ex, e] at h1
        exact Bool.noConfusion h1
    rw [updL_out w q (updL c beta) (onL_false w q eq)]
    exact updL_in w beta _ _ e
  | false =>
    rw [updL_out w beta (updL c q) (onL_false w beta e)]
    cases e2 : onL w q with
    | true => exact updL_in w q _ _ e2
    | false =>
      rw [updL_out w q c (onL_false w q e2), updL_out w q (updL c beta) (onL_false w q e2),
        updL_out w beta c (onL_false w beta e)]

end Found.Pnp580

#print axioms Found.Pnp580.onL_fsts
#print axioms Found.Pnp580.onL_in
#print axioms Found.Pnp580.updL_over
#print axioms Found.Pnp580.updL_swap
