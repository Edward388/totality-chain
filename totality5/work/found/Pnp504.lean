/-
  T330 piece 504. found/Pnp504 -- every call of the counting algorithm keeps the invariant (route W,
  algorithmic side: Impagliazzo, Matthews and Paturi 2012, Section 3; the size bookkeeping of
  Lemma 3.4 along the whole recursion).

  Calls k L D U t b f n M says that the call of cntRec at depth t + 1 on f with n variables has the
  invariant (layered of depth t + 1, leaf terms consistent, of width at most k and on the n
  variables, at most M leaves), and that so do all its recursive calls, the call on NX x having
  L n variables and the leaf bound nb M (L n) k. If n = L n + D n and U n ∈ UM (L n) (D n) for
  every n, the invariant at the top gives Calls for the whole recursion (calls_inv). The leaf
  bounds along the recursion are mb L k t n M (mb_top: the bound at the top is M).
    * Inv1, Calls, calls_top, calls_inv, mb, mb_zero.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp503
import found.Pnp495

namespace Found.Pnp504

open Found.Pnp383 (LC)
open Found.Pnp384 (Lay)
open Found.Pnp385 (lvD)
open Found.Pnp387 (AllT)
open Found.Pnp461 (pre)
open Found.Pnp469 (Ok)
open Found.Pnp471 (UM)
open Found.Pnp472 (grp)
open Found.Pnp491 (NX)
open Found.Pnp501 (nb)
open Found.Pnp503 (nx_step)

/-- The invariant of one call at depth t + 1. -/
def Inv1 (k t : Nat) (b : Bool) (f : LC) (n M : Nat) : Prop :=
  Lay (t + 1) b f /\ AllT (Ok n k) f /\ (lvD f).length <= M

/-- The invariant holds at this call and at all its recursive calls. -/
def Calls (k : Nat) (L D : Nat -> Nat) (U : Nat -> List Bool) : Nat -> Bool -> LC -> Nat -> Nat -> Prop
  | 0, b, f, n, M => Inv1 k 0 b f n M
  | t + 1, b, f, n, M => Inv1 k (t + 1) b f n M /\
      forall x, x ∈ grp k (lvD (pre (t + 2) b f)) (D n) (U n) ->
        Calls k L D U t b (NX k t b f x) (L n) (nb M (L n) k)

theorem calls_top (k : Nat) (L D : Nat -> Nat) (U : Nat -> List Bool) :
    forall (t : Nat) (b : Bool) (f : LC) (n M : Nat), Calls k L D U t b f n M -> Inv1 k t b f n M
  | 0, _, _, _, _, h => h
  | _ + 1, _, _, _, _, h => h.1

/-- The invariant at the top gives the invariant at every call. -/
theorem calls_inv (k : Nat) (hk : 1 <= k) (L D : Nat -> Nat) (U : Nat -> List Bool)
    (hLD : forall n, L n + D n = n) (hU : forall n, U n ∈ UM (L n) (D n)) :
    forall (t : Nat) (b : Bool) (f : LC) (n M : Nat), Inv1 k t b f n M -> Calls k L D U t b f n M
  | 0, _, _, _, _, h => h
  | t + 1, b, f, n, M, h => by
    refine And.intro h (fun x hx => ?_)
    have e := hLD n
    have hO' : AllT (Ok (L n + D n) k) f := by rw [e]; exact h.2.1
    have hs := nx_step k t hk b f (L n) (D n) M h.1 hO' h.2.2 (U n) (hU n) x hx
    exact calls_inv k hk L D U hLD hU t b (NX k t b f x) (L n) (nb M (L n) k) hs

/-- The leaf bound after t levels. -/
def mb (L : Nat -> Nat) (k : Nat) : Nat -> Nat -> Nat -> Nat
  | 0, _, M => M
  | t + 1, n, M => mb L k t (L n) (nb M (L n) k)

theorem mb_zero (L : Nat -> Nat) (k n M : Nat) : mb L k 0 n M = M := rfl

end Found.Pnp504

#print axioms Found.Pnp504.calls_top
#print axioms Found.Pnp504.calls_inv
#print axioms Found.Pnp504.mb_zero
