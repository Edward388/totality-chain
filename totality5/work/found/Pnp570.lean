/-
  T330 piece 570. found/Pnp570 -- the average number of leaves of the adaptive tree (route W,
  algorithmic side: Pnp568.leaf_ratio summed over depths with Pnp569).

  Fix l stars among l + d variables with d >= 32 w l. For each depth s <= l the leaf pairs at depth
  s satisfy  # 2^s <= 2^m cR (l+d) l  (leaf_s), and summing over depths
      (#depth 0 + ... + #depth S) 2^S + B <= B 2^(S+1),   B = 2^m cR (l+d) l      (leaf_avg),
  so over all restrictions with l stars the adaptive trees have at most 2^(m+1) cR (l+d) l leaves
  in all, i.e. on average at most 2^(m+1) leaves per restriction.
    * geo_sumB, leaf_s, leaf_avg.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp568
import found.Pnp569

namespace Found.Pnp570

open Found.Pnp337 (Term DNF)
open Found.Pnp339 (DT vs)
open Found.Pnp350 (Cst)
open Found.Pnp369 (VK cR)
open Found.Pnp567 (leafPairs)
open Found.Pnp568 (leaf_ratio)
open Found.Pnp569 (sumTo geo_step halve)

/-- geo_sum with the hypothesis only up to S. -/
theorem geo_sumB (a : Nat -> Nat) (B : Nat) :
    forall S, (forall s, s <= S -> a s * 2 ^ s <= B) -> sumTo a S * 2 ^ S + B <= B * 2 ^ (S + 1)
  | 0, h => by
    have h0 : a 0 * 1 <= B := h 0 (Nat.le_refl 0)
    have e0 : a 0 * 1 = a 0 := Nat.mul_one (a 0)
    rw [e0] at h0
    show a 0 * 1 + B <= B * (1 * 2)
    have e1 : a 0 * 1 + B = a 0 + B := by rw [e0]
    have e2 : B * (1 * 2) = B + B := by lib_nat
    rw [e1, e2]
    exact Nat.add_le_add_right h0 B
  | S + 1, h => geo_step (sumTo a S) (a (S + 1)) (2 ^ S) B
      (geo_sumB a B S (fun s hs => h s (Nat.le_succ_of_le hs))) (h (S + 1) (Nat.le_refl _))

theorem two_c (w L : Nat) : 2 * (16 * w * L) = 32 * w * L := by lib_nat

theorem assoc3 (A C P : Nat) : A * (C * P) = (A * C) * P := by lib_nat

/-- Leaves at depth s, against all restrictions with l stars. -/
theorem leaf_s (h : (Nat -> Option Bool) -> DT) (hh : forall sigma, Exists fun c => h sigma = .leaf c)
    (kk : Nat) (Ds : List DNF) (l d w : Nat) (hcs : forall D, D ∈ Ds -> forall t, t ∈ D -> Cst t)
    (hn : forall D, D ∈ Ds -> forall t : Term, t ∈ D -> forall u, u ∈ vs t -> u < l + d)
    (hw : forall D, D ∈ Ds -> forall t, t ∈ D -> t.length <= w) (hd : 32 * w * l <= d) (hc : 1 <= 16 * w * l)
    (s : Nat) (hs : s <= l) :
    (leafPairs h kk Ds s (VK (l + d) l)).length * 2 ^ s <= 2 ^ Ds.length * cR (l + d) l := by
  obtain ⟨k, hk⟩ := Nat.le.dest hs
  have e : k + s = l := (Nat.add_comm k s).trans hk
  subst e
  have hr := leaf_ratio h hh kk Ds k s d w hcs hn hw
  refine halve _ _ (16 * w * (k + s)) s hc ?_
  have h2 : 2 * (16 * w * (k + s)) <= d := by rw [two_c]; exact hd
  have h3 := Nat.mul_le_mul_left (leafPairs h kk Ds s (VK (k + s + d) (k + s))).length
    (Found.Pnp101.pow_le h2 s)
  rw [assoc3 (2 ^ Ds.length) (cR (k + s + d) (k + s)) ((16 * w * (k + s)) ^ s)] at hr
  exact Nat.le_trans h3 hr

/-- All leaves up to depth S, against all restrictions with l stars. -/
theorem leaf_avg (h : (Nat -> Option Bool) -> DT) (hh : forall sigma, Exists fun c => h sigma = .leaf c)
    (kk : Nat) (Ds : List DNF) (l d w : Nat) (hcs : forall D, D ∈ Ds -> forall t, t ∈ D -> Cst t)
    (hn : forall D, D ∈ Ds -> forall t : Term, t ∈ D -> forall u, u ∈ vs t -> u < l + d)
    (hw : forall D, D ∈ Ds -> forall t, t ∈ D -> t.length <= w) (hd : 32 * w * l <= d) (hc : 1 <= 16 * w * l)
    (S : Nat) (hS : S <= l) :
    sumTo (fun s => (leafPairs h kk Ds s (VK (l + d) l)).length) S * 2 ^ S + 2 ^ Ds.length * cR (l + d) l <=
      2 ^ Ds.length * cR (l + d) l * 2 ^ (S + 1) :=
  geo_sumB _ _ S (fun s hs => leaf_s h hh kk Ds l d w hcs hn hw hd hc s (Nat.le_trans hs hS))

end Found.Pnp570

#print axioms Found.Pnp570.geo_sumB
#print axioms Found.Pnp570.two_c
#print axioms Found.Pnp570.assoc3
#print axioms Found.Pnp570.leaf_s
#print axioms Found.Pnp570.leaf_avg
