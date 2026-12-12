/-
  T330 piece 356. found/Pnp356 -- full term blocks of a path of the canonical tree (route W,
  algorithmic side: nineteenth piece toward satisfiability of bounded-depth circuits; the block
  structure Pnp345.Blk strengthened by what the decoder needs: after a block that is not the last,
  every variable of its term is assigned).

  BlkF is Blk with, for a block p1 followed by more of the path, the extra clause that every
  variable of the term is assigned in rho extended by p1. Every path of the canonical tree has this
  structure (ct_blocksF), by Pnp347.qry_split_full.
    * BlkF;
    * ct_blocksF.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp355

namespace Found.Pnp356

open Found.Pnp337 (DNF evalTerm)
open Found.Pnp339 (DT qry vs ct falsT Asg)
open Found.Pnp341 (Follows)
open Found.Pnp344 (updL)
open Found.Pnp345 (follows_leaf)
open Found.Pnp347 (qry_split_full)

/-- The full block structure of a path p of the canonical tree of D under rho. -/
def BlkF : DNF -> (Nat -> Option Bool) -> List (Nat × Bool) -> Prop
  | [], _, p => p = []
  | t :: D, rho, p =>
    (falsT rho t = true /\ BlkF D rho p) \/
    (falsT rho t = false /\
      ((forall x, x ∈ p -> x.1 ∈ vs t) \/
        Exists fun p1 : List (Nat × Bool) => Exists fun p2 : List (Nat × Bool) =>
          p = p1 ++ p2 /\ (forall x, x ∈ p1 -> x.1 ∈ vs t) /\
          (forall v, v ∈ vs t -> Asg (updL rho p1) v) /\
          (p2 = [] \/ (evalTerm (Found.Pnp329.ext (updL rho p1)) t = false /\
            BlkF D (updL rho p1) p2))))

/-- Every path of the canonical tree has the full block structure. -/
theorem ct_blocksF : forall (D : DNF) (rho : Nat -> Option Bool) (p : List (Nat × Bool)) (T' : DT),
    Follows p (ct D rho) T' -> BlkF D rho p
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
      exact Or.inl (And.intro hft (ct_blocksF D rho p T' hf))
    | false =>
      rw [hft] at hf
      refine Or.inr (And.intro hft ?_)
      cases qry_split_full _ (vs t) rho p T' hf with
      | inr h => exact Or.inl h
      | inl h =>
        obtain ⟨p1, p2, ep, hm, ha, hf2⟩ := h
        refine Or.inr (Exists.intro p1 (Exists.intro p2 (And.intro ep (And.intro hm (And.intro ha ?_)))))
        revert hf2
        cases hv : evalTerm (Found.Pnp329.ext (updL rho p1)) t with
        | true =>
          intro hf2
          exact Or.inl (follows_leaf true p2 T' hf2)
        | false =>
          intro hf2
          exact Or.inr (And.intro (by first | exact hv | rfl) (ct_blocksF D (updL rho p1) p2 T' hf2))

end Found.Pnp356

#print axioms Found.Pnp356.BlkF
#print axioms Found.Pnp356.ct_blocksF
