/-
  T330 piece 1224. found/Pnp1224 -- few predecessors in G - J (route (a)-2, step (vii), PNP_MAP note 91
  progress 24, step S8 of the PPST segregator theorem: under the hypotheses of Pnp1223.pre_cone, if
  every block has at most d vertices below N and every vertex below N has coarse block at most T,
  then every vertex v below N has all its predecessors in G - J in one list of length at most
  (k+1)^T d: the vertices of the blocks in the depth-T cone of the block of v (preds_bound)).

  blockL; mem_blockL, preds_bound.
    * blockL; mem_blockL, preds_bound.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1223
import found.Pnp1129

namespace Found.Pnp1224

open Found.Pnp1179 (pw)
open Found.Pnp1222 (catMap cone mem_catMap len_catMap len_cone cone_add)
open Found.Pnp1223 (Edge Pre arcs bad filt rng mem_filt mem_rng len_arcs pre_cone pre_lt)
open Found.Pnp678 (beq_self)

/-- The vertices below N of block X. -/
def blockL (bk : Nat -> Nat) (N X : Nat) : List Nat := filt (fun b => Nat.beq (bk b) X) (rng N)

theorem mem_blockL (bk : Nat -> Nat) (N u : Nat) (hu : u < N) : u ∈ blockL bk N (bk u) :=
  mem_filt _ u (beq_self (bk u)) (rng N) (mem_rng u N hu)

theorem preds_bound (G : List (Nat -> Option Nat)) (J A : Nat -> Bool) (bk bk' : Nat -> Nat) (N M k d T : Nat)
    (hG : forall pg, pg ∈ G -> forall j w, pg j = some w -> w < j)
    (hJA : forall x, J x = false -> A x = false) (hJB : forall x, J x = false -> bad G A bk N M k (bk x) = false)
    (hM : forall x, x < N -> bk x < M)
    (hstep : forall u v, Edge G u v -> J u = false -> J v = false -> v < N ->
      (bk u = bk v /\ bk' u <= bk' v) \/ (Not (bk u = bk v) /\ bk' u < bk' v))
    (hd : forall X, (blockL bk N X).length <= d) (hT : forall v, v < N -> bk' v <= T)
    (v : Nat) (hv : v < N) :
    Exists fun L : List Nat => L.length <= pw (k + 1) T * d /\ forall u, Pre G J u v -> u ∈ L := by
  refine ⟨catMap (blockL bk N) (cone (arcs G A bk N M k) T (bk v)), ?_, fun u hu => ?_⟩
  · exact Nat.le_trans (len_catMap _ d hd _)
      (Nat.mul_le_mul_right d (len_cone _ k (fun Y => len_arcs G A bk N M k Y) T (bk v)))
  · obtain ⟨s, hs, m⟩ := pre_cone G J A bk bk' N M k hG hJA hJB hM hstep u v hu hv
    obtain ⟨c, ec⟩ := Found.Pnp1129.le_ex (Nat.le_trans (Nat.le_trans (Nat.le_add_left s (bk' u)) hs) (hT v hv))
    have m' : bk u ∈ cone (arcs G A bk N M k) T (bk v) := by
      rw [ec]; exact cone_add _ s (bk u) (bk v) m c
    exact mem_catMap _ u _ (bk u) m' (mem_blockL bk N u (Nat.lt_trans (pre_lt G J hG u v hu) hv))

end Found.Pnp1224

#print axioms Found.Pnp1224.mem_blockL
#print axioms Found.Pnp1224.preds_bound
