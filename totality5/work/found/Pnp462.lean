/-
  T330 piece 462. found/Pnp462 -- iterating the one-level step of the depth reduction (route W,
  algorithmic side: Impagliazzo, Matthews and Paturi 2012, Lemma 3.4 repeated).

  iterC k n b f rs applies the step circuit of Pnp461 once per pair (restriction, region) of rs,
  starting at level n and going down one level each time. GoodIt says that the assignment a is
  consistent with each restriction and lies in each region, for the circuit current at that
  level. Then from a layered circuit with t + s levels and s pairs the result is layered with t
  levels and has the value of f at a (iter_ev).
    * RR, iterC, GoodIt;
    * iter_ev.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp461
import found.Pnp329
import found.Pnp383
import found.Pnp384
import found.Pnp385
import found.Pnp451
import found.Pnp459

namespace Found.Pnp462

open Found.Pnp329 (Cons)
open Found.Pnp383 (LC evC)
open Found.Pnp384 (Lay)
open Found.Pnp385 (lvD)
open Found.Pnp451 (InReg)
open Found.Pnp459 (Wd)
open Found.Pnp461 (pre stepC step_any)

abbrev RR := (Nat -> Option Bool) × (List (Nat × Bool) × List Bool)

/-- Apply the step once per pair, going down from level n. -/
def iterC (k : Nat) : Nat -> Bool -> LC -> List RR -> LC
  | 0, _, f, _ => f
  | _ + 1, _, f, [] => f
  | n + 1, b, f, r :: rs => iterC k n b (stepC k n b f r.1 r.2) rs

/-- The assignment lies in every region along the way. -/
def GoodIt (k : Nat) (a : Nat -> Bool) : Nat -> Bool -> LC -> List RR -> Prop
  | 0, _, _, _ => True
  | _ + 1, _, _, [] => True
  | n + 1, b, f, r :: rs => Cons a r.1 /\ InReg k a (lvD (pre (n + 1) b f)) r.1 r.2 /\
      GoodIt k a n b (stepC k n b f r.1 r.2) rs

theorem iter_ev (k t : Nat) (a : Nat -> Bool) (b : Bool) : forall (s : Nat) (f : LC) (rs : List RR),
    Lay (t + s) b f -> rs.length = s -> GoodIt k a (t + s) b f rs ->
    Lay t b (iterC k (t + s) b f rs) /\ evC a (iterC k (t + s) b f rs) = evC a f
  | 0, f, rs, hl, hn, _ => by
    cases rs with
    | cons _ _ => cases hn
    | nil =>
      cases t with
      | zero => exact ⟨hl, rfl⟩
      | succ _ => exact ⟨hl, rfl⟩
  | s + 1, f, [], _, hn, _ => by cases hn
  | s + 1, f, r :: rs, hl, hn, hg => by
    have hn' : rs.length = s := Nat.succ.inj hn
    obtain ⟨hc, hr, hg'⟩ := hg
    obtain ⟨h1, _, h3⟩ := step_any k (t + s) b f hl a r.1 r.2 hc hr
    obtain ⟨i1, i2⟩ := iter_ev k t a b s (stepC k (t + s) b f r.1 r.2) rs h1 hn' hg'
    refine ⟨i1, ?_⟩
    show evC a (iterC k (t + s) b (stepC k (t + s) b f r.1 r.2) rs) = evC a f
    rw [i2, h3]

end Found.Pnp462

#print axioms Found.Pnp462.iter_ev
