/-
  T330 piece 568. found/Pnp568 -- the leaf count of the adaptive tree in ratio form (route W,
  algorithmic side: Pnp567.leaf_count against all restrictions with the same number of stars).

  With the ratio of Pnp374.cr_ratio, for l = k + s stars among k + s + d variables,
      #{(rho, leaf path of length s of seqK at rho)} * d^s <= 2^m * cR (k+s+d) (k+s) * (16 w (k+s))^s
  (leaf_ratio): on average over restrictions with l stars, the adaptive tree has at most
  2^m (16 w l / d)^s leaves at depth s.
    * leaf_ratio.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp567
import lib.Semi

namespace Found.Pnp568

open Found.Pnp337 (Term DNF)
open Found.Pnp339 (DT vs)
open Found.Pnp350 (Cst)
open Found.Pnp369 (VK cR)
open Found.Pnp374 (cr_ratio mul_pow')
open Found.Pnp440 (a1 a2)
open Found.Pnp567 (leafPairs leaf_count)

/-- The leaves at depth s of the adaptive tree, against all restrictions with k + s stars. -/
theorem leaf_ratio (h : (Nat -> Option Bool) -> DT) (hh : forall sigma, Exists fun c => h sigma = .leaf c)
    (kk : Nat) (Ds : List DNF) (k s d w : Nat) (hcs : forall D, D ∈ Ds -> forall t, t ∈ D -> Cst t)
    (hn : forall D, D ∈ Ds -> forall t : Term, t ∈ D -> forall u, u ∈ vs t -> u < k + s + d)
    (hw : forall D, D ∈ Ds -> forall t, t ∈ D -> t.length <= w) :
    (leafPairs h kk Ds s (VK (k + s + d) (k + s))).length * d ^ s <=
      2 ^ Ds.length * (cR (k + s + d) (k + s) * (16 * w * (k + s)) ^ s) := by
  have hb := leaf_count h hh kk Ds (k + s + d) k s w hcs hn hw
  have hr := cr_ratio (k + s + d) d s k (Nat.le_refl _)
  have h1 := Nat.mul_le_mul_right (d ^ s) hb
  rw [a1 (2 ^ Ds.length) (cR (k + s + d) k) ((w * 4 * 2) ^ s) (d ^ s)] at h1
  have h2 := Nat.mul_le_mul_left (2 ^ Ds.length) (Nat.mul_le_mul_left ((w * 4 * 2) ^ s) hr)
  rw [a2 (2 ^ Ds.length) ((w * 4 * 2) ^ s) ((2 * (k + s)) ^ s) (cR (k + s + d) (k + s))] at h2
  have e8 : 16 * w * (k + s) = (w * 4 * 2) * (2 * (k + s)) := by lib_nat
  rw [e8, mul_pow']
  exact Nat.le_trans h1 h2

end Found.Pnp568

#print axioms Found.Pnp568.leaf_ratio
