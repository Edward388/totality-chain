/-
  T330 piece 450. found/Pnp450 -- the region count against all restrictions with l stars (route W,
  algorithmic side: Impagliazzo, Matthews and Paturi 2012, Lemma 3.3).

  With Pnp449.region_count for restrictions with k0 = l - s stars and Pnp374.cr_ratio
  (cR n k0 d^s <= (2 l)^s cR n l when k0 + s + d <= n): for l = k0 + s stars among n = l + d
  variables,
      #{(rho, region of rho with a path of length s)} * d^s <= cnt m t * cR n l * (16 w l)^s,
  for s < (k+1)(t+1) (region_ratio). Summed over s this is the expected number of regions in the
  analysis of Lemma 3.3, here as a count over all restrictions.
    * region_ratio.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp449
import lib.Semi

namespace Found.Pnp450

open Found.Pnp337 (Term DNF)
open Found.Pnp339 (vs)
open Found.Pnp350 (Cst)
open Found.Pnp365 (get)
open Found.Pnp368 (NodupB)
open Found.Pnp369 (VK cR)
open Found.Pnp374 (cr_ratio mul_pow')
open Found.Pnp440 (a1 a2)
open Found.Pnp441 (e1)
open Found.Pnp442 (cnt)
open Found.Pnp446 (regs)
open Found.Pnp449 (eqTR region_count)

theorem region_ratio (Ds : List DNF) (k0 s d w k t : Nat)
    (hst : s < (k + 1) * (t + 1)) (hcs : forall D, D ∈ Ds -> forall tm, tm ∈ D -> Cst tm)
    (hn : forall D, D ∈ Ds -> forall tm : Term, tm ∈ D -> forall u, u ∈ vs tm -> u < k0 + s + d)
    (hw : forall D, D ∈ Ds -> forall tm, tm ∈ D -> tm.length <= w)
    (L : List ((List (Option Bool) × List (Nat × Bool)) × List Bool)) (hL : NodupB eqTR L)
    (hb : forall x, x ∈ L -> x.1.1 ∈ VK (k0 + s + d) (k0 + s) /\ (x.1.2, x.2) ∈ regs k Ds (get x.1.1) /\
      x.1.2.length = s) :
    L.length * d ^ s <= cnt Ds.length t * (cR (k0 + s + d) (k0 + s) * (16 * w * (k0 + s)) ^ s) := by
  have hc := region_count Ds (k0 + s + d) k0 s w k t hst hcs hn hw L hL hb
  have hr := cr_ratio (k0 + s + d) d s k0 (Nat.le_refl _)
  have h1 := Nat.mul_le_mul_right (d ^ s) hc
  rw [a1 (cnt Ds.length t) (cR (k0 + s + d) k0) ((w * 4 * 2) ^ s) (d ^ s)] at h1
  have h2 := Nat.mul_le_mul_left (cnt Ds.length t) (Nat.mul_le_mul_left ((w * 4 * 2) ^ s) hr)
  rw [a2 (cnt Ds.length t) ((w * 4 * 2) ^ s) ((2 * (k0 + s)) ^ s) (cR (k0 + s + d) (k0 + s))] at h2
  have e8 : 16 * w * (k0 + s) = (w * 4 * 2) * (2 * (k0 + s)) := by lib_nat
  rw [e8, mul_pow']
  exact Nat.le_trans h1 h2

end Found.Pnp450

#print axioms Found.Pnp450.region_ratio
