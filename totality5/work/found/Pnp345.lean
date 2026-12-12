/-
  T330 piece 345. found/Pnp345 -- the term blocks of a path of the canonical tree (route W,
  algorithmic side: eighth piece toward satisfiability of bounded-depth circuits; Razborov's
  encoding of a long path records, block by block, the term that the block queries).

  Blk D rho p says how a path p of the canonical tree of D under rho is made: terms falsified by rho
  are skipped; at the first term t that is not, either p queries only variables of t (the last,
  possibly partial, block), or p is a block p1 of variables of t followed by p2, where p2 is empty or
  t is false at rho extended by p1 and p2 is made in the same way from the remaining terms at that
  extension. Every path of the canonical tree is of this form (ct_blocks).
    * Blk;
    * follows_leaf, ct_blocks.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp344

namespace Found.Pnp345

open Found.Pnp337 (DNF evalTerm)
open Found.Pnp339 (DT qry vs ct falsT)
open Found.Pnp341 (Follows)
open Found.Pnp344 (updL qry_split)

/-- The block structure of a path p of the canonical tree of D under rho. -/
def Blk : DNF -> (Nat -> Option Bool) -> List (Nat × Bool) -> Prop
  | [], _, p => p = []
  | t :: D, rho, p =>
    (falsT rho t = true /\ Blk D rho p) \/
    (falsT rho t = false /\
      ((forall x, x ∈ p -> x.1 ∈ vs t) \/
        Exists fun p1 : List (Nat × Bool) => Exists fun p2 : List (Nat × Bool) =>
          p = p1 ++ p2 /\ (forall x, x ∈ p1 -> x.1 ∈ vs t) /\
          (p2 = [] \/ (evalTerm (Found.Pnp329.ext (updL rho p1)) t = false /\
            Blk D (updL rho p1) p2))))

theorem follows_leaf (c : Bool) : forall (p : List (Nat × Bool)) (T' : DT),
    Follows p (.leaf c) T' -> p = []
  | [], _, _ => rfl
  | _ :: _, _, hf => False.elim hf

/-- Every path of the canonical tree has the block structure Blk. -/
theorem ct_blocks : forall (D : DNF) (rho : Nat -> Option Bool) (p : List (Nat × Bool)) (T' : DT),
    Follows p (ct D rho) T' -> Blk D rho p
  | [], _, p, T', hf => follows_leaf false p T' hf
  | t :: D, rho, p, T', hf => by
    have e : ct (t :: D) rho = (match falsT rho t with
        | true => ct D rho
        | false => qry (fun r => match evalTerm (Found.Pnp329.ext r) t with
            | true => .leaf true
            | false => ct D r) (vs t) rho) := rfl
    rw [e] at hf
    cases hft : falsT rho t with
    | true =>
      rw [hft] at hf
      exact Or.inl (And.intro hft (ct_blocks D rho p T' hf))
    | false =>
      rw [hft] at hf
      refine Or.inr (And.intro hft ?_)
      cases qry_split _ (vs t) rho p T' hf with
      | inr h => exact Or.inl h
      | inl h =>
        obtain ⟨p1, p2, ep, hm, hf2⟩ := h
        refine Or.inr (Exists.intro p1 (Exists.intro p2 (And.intro ep (And.intro hm ?_))))
        revert hf2
        cases hv : evalTerm (Found.Pnp329.ext (updL rho p1)) t with
        | true =>
          intro hf2
          exact Or.inl (follows_leaf true p2 T' hf2)
        | false =>
          intro hf2
          exact Or.inr (And.intro (by first | exact hv | rfl) (ct_blocks D (updL rho p1) p2 T' hf2))

end Found.Pnp345

#print axioms Found.Pnp345.Blk
#print axioms Found.Pnp345.follows_leaf
#print axioms Found.Pnp345.ct_blocks
