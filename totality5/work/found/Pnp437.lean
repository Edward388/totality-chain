/-
  T330 piece 437. found/Pnp437 -- the canonical tree of a sequence queries only free variables
  (route W, algorithmic side: eleventh counting piece of the extended switching lemma).

  Pnp343.ct_good for the canonical tree of a sequence (Pnp426.seqT): two NF paths joined, the second
  for the state after the first, form an NF path (nf_join, the converse of Pnp364.nf_app), so by
  Pnp431.graft_split every path of seqT h Ds rho is NF for rho when h ends in leaves (seqT_good).
  The counting uses it for the distinct, free block variables of a long path.
    * nf_join, leaf_good, seqT_good.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp436

namespace Found.Pnp437

open Found.Pnp327 (upd)
open Found.Pnp337 (DNF)
open Found.Pnp339 (DT ct)
open Found.Pnp341 (Follows)
open Found.Pnp343 (NF Good ct_good)
open Found.Pnp344 (updL)
open Found.Pnp345 (follows_leaf)
open Found.Pnp426 (seqT)
open Found.Pnp431 (graft_split)

/-- Two NF paths joined form an NF path. -/
theorem nf_join : forall (p1 p2 : List (Nat × Bool)) (rho : Nat -> Option Bool),
    NF rho p1 -> NF (updL rho p1) p2 -> NF rho (p1 ++ p2)
  | [], _, _, _, h2 => h2
  | (v, b) :: p1, p2, rho, h1, h2 => And.intro h1.1 (nf_join p1 p2 (upd rho v b) h1.2 h2)

theorem leaf_good (rho : Nat -> Option Bool) (c : Bool) : Good rho (.leaf c) := by
  intro p T' hf
  rw [follows_leaf c p T' hf]
  exact True.intro

/-- Every path of the canonical tree of a sequence is NF. -/
theorem seqT_good (h : (Nat -> Option Bool) -> DT) (hh : forall sigma, Exists fun c => h sigma = .leaf c) :
    forall (Ds : List DNF) (rho : Nat -> Option Bool), Good rho (seqT h Ds rho)
  | [], rho => by
    obtain ⟨c, hc⟩ := hh rho
    show Good rho (h rho)
    rw [hc]; exact leaf_good rho c
  | D :: Ds, rho => by
    intro p T' hf
    cases graft_split (seqT h Ds) (ct D rho) rho p T' (ct_good D rho) hf with
    | inl h1 =>
      obtain ⟨T'', hT⟩ := h1
      exact ct_good D rho p T'' hT
    | inr h2 =>
      obtain ⟨p1, p2, c, ep, h1, h3⟩ := h2
      rw [ep]
      exact nf_join p1 p2 rho (ct_good D rho p1 (.leaf c) h1) (seqT_good h hh Ds (updL rho p1) p2 T' h3)

end Found.Pnp437

#print axioms Found.Pnp437.nf_join
#print axioms Found.Pnp437.leaf_good
#print axioms Found.Pnp437.seqT_good
