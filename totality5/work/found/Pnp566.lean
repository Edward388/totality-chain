/-
  T330 piece 566. found/Pnp566 -- every path of the adaptive tree is a bad pair (route W,
  algorithmic side: the leaves of the adaptive tree of Pnp551 are counted by Pnp565).

  For a path p of seqK h k Ds (get v), the block chains of Pnp561.seqK_chain2 carry p, the path is
  NF (Pnp551.seqK_good) with distinct variables, so (v, p) is a bad pair of length |p| over Ds
  (path_badP). With Pnp565.bad_count_allP, the pairs (restriction with k + s stars, path of length
  s of its adaptive tree) number at most 2^m cR n k (8 w)^s.
    * path_badP.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp565

namespace Found.Pnp566

open Found.Pnp337 (Term DNF)
open Found.Pnp339 (DT vs)
open Found.Pnp341 (Follows)
open Found.Pnp350 (Cst)
open Found.Pnp365 (get)
open Found.Pnp367 (nf_dist)
open Found.Pnp551 (seqK seqK_good)
open Found.Pnp561 (seqK_chain2)
open Found.Pnp565 (BadP0)

/-- A path of the adaptive tree is a bad pair. -/
theorem path_badP (h : (Nat -> Option Bool) -> DT) (hh : forall sigma, Exists fun c => h sigma = .leaf c)
    (k : Nat) (Ds : List DNF) (n : Nat) (hcs : forall D, D ∈ Ds -> forall t, t ∈ D -> Cst t)
    (hn : forall D, D ∈ Ds -> forall t : Term, t ∈ D -> forall u, u ∈ vs t -> u < n)
    (v : List (Option Bool)) (p : List (Nat × Bool)) (T' : DT) (hf : Follows p (seqK h k Ds (get v)) T') :
    BadP0 Ds n p.length (v, p) := by
  obtain ⟨bss, hc, hp, hpb, hsz, ha, hv⟩ := seqK_chain2 h hh k Ds (get v) p T' hcs hf
  have hnf := seqK_good h hh k Ds (get v) p T' hf
  refine ⟨bss, hc, hpb, hsz, ?_, by rw [hp], by rw [hp]; exact ha, fun u hu => ?_, by rw [hp]; exact hnf, hp⟩
  · rw [ha]; exact nf_dist p (get v) hnf
  · obtain ⟨D, hD, t, ht', hut⟩ := hv u hu
    exact hn D hD t ht' u hut

end Found.Pnp566

#print axioms Found.Pnp566.path_badP
