/-
  T330 piece 589. found/Pnp589 -- the average number of leaves of the IMP-style tree (route W,
  algorithmic side: q7 of the IMP-style tree, the factor 2^m of Pnp570 removed).

  A path of length s has R rounds with (k+1) R <= s < (k+1)(R+1) (exR). When m + 1 <= q^(k+1),
  (m+1)^R <= q^s (bound_M, pow_mono), so with Pnp588.leaf_countQ and Pnp374.cr_ratio, for l = k0 + s
  stars among l + d variables and c = q (8 w) 2 (2 l), 1 <= c, 2 c <= d,
      #{(rho, leaf path of length s)} 2^s <= cR (l+d) l                    (leaf_sQ),
  and summing over depths S <= l (Pnp570.geo_sumB)
      (#depth 0 + ... + #depth S) 2^S + B <= B 2^(S+1),   B = cR (l+d) l    (leaf_avgQ):
  over all restrictions with l stars the IMP-style trees have at most 2 cR (l+d) l leaves of depth
  at most l in all, i.e. on average at most 2 leaves per restriction, for any number m of DNFs with
  m + 1 <= q^(k+1).
    * exR, pow_add', one_pow', pow_mono, bound_M, r1, r2, leaf_sQ, leaf_avgQ.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp588
import found.Pnp570

namespace Found.Pnp589

open Found.Pnp337 (Term DNF)
open Found.Pnp339 (DT vs)
open Found.Pnp350 (Cst)
open Found.Pnp369 (VK cR)
open Found.Pnp374 (cr_ratio mul_pow')
open Found.Pnp569 (sumTo halve)
open Found.Pnp570 (geo_sumB)
open Found.Pnp588 (leafPairsQ leaf_countQ)

/-- Every length has a number of full rounds. -/
theorem exR (k : Nat) : forall s : Nat, Exists fun R : Nat => (k + 1) * R <= s /\ s < (k + 1) * (R + 1)
  | 0 => ⟨0, Nat.le_refl 0, Nat.lt_of_lt_of_le (Nat.succ_pos k) (Nat.le_of_eq (Nat.mul_one (k + 1)).symm)⟩
  | s + 1 => by
    obtain ⟨R, h1, h2⟩ := exR k s
    cases Nat.lt_or_ge (s + 1) ((k + 1) * (R + 1)) with
    | inl h => exact ⟨R, Nat.le_succ_of_le h1, h⟩
    | inr h =>
      refine ⟨R + 1, h, ?_⟩
      show s + 1 < (k + 1) * (R + 1) + (k + 1)
      exact Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h2)
        (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le k)) _))

theorem r0 (A B C : Nat) : A * B * C = A * (B * C) := by lib_nat

theorem pow_add' (q x : Nat) : forall y, q ^ (x + y) = q ^ x * q ^ y
  | 0 => (Nat.mul_one _).symm
  | y + 1 => by
    show q ^ (x + y) * q = q ^ x * (q ^ y * q)
    rw [pow_add' q x y]
    exact r0 _ _ _

theorem one_pow' : forall j : Nat, 1 ^ j = 1
  | 0 => rfl
  | j + 1 => by
    show 1 ^ j * 1 = 1
    rw [Nat.mul_one]
    exact one_pow' j

theorem pow_mono (q : Nat) (hq : 1 <= q) (a b : Nat) (h : a <= b) : q ^ a <= q ^ b := by
  obtain ⟨j, hj⟩ := Nat.le.dest h
  rw [← hj, pow_add']
  have h1 : 1 <= q ^ j := by
    have h0 := Found.Pnp101.pow_le hq j
    rw [one_pow'] at h0
    exact h0
  have h2 := Nat.mul_le_mul_left (q ^ a) h1
  rw [Nat.mul_one] at h2
  exact h2

theorem bound_M (m q k : Nat) (hq : m + 1 <= q ^ (k + 1)) : forall R, (m + 1) ^ R <= q ^ ((k + 1) * R)
  | 0 => Nat.le_refl 1
  | R + 1 => by
    show (m + 1) ^ R * (m + 1) <= q ^ ((k + 1) * R + (k + 1))
    rw [pow_add']
    exact Nat.le_trans (Nat.mul_le_mul_right (m + 1) (bound_M m q k hq R))
      (Nat.mul_le_mul_left (q ^ ((k + 1) * R)) hq)

theorem r1 (M W T C D : Nat) : ((M * W) * (T * C)) * D = (M * W * T) * (C * D) := by lib_nat

theorem r2 (Q W T P C : Nat) : (Q * W * T) * (P * C) = C * (Q * W * T * P) := by lib_nat

/-- Leaves at depth s of the IMP-style tree, against all restrictions with k0 + s stars. -/
theorem leaf_sQ (h : (Nat -> Option Bool) -> DT) (hh : forall sigma, Exists fun c => h sigma = .leaf c)
    (k fuel : Nat) (Ds : List DNF) (k0 s d w q : Nat) (hcs : forall D, D ∈ Ds -> forall t, t ∈ D -> Cst t)
    (hn : forall D, D ∈ Ds -> forall t : Term, t ∈ D -> forall u, u ∈ vs t -> u < k0 + s + d)
    (hw : forall D, D ∈ Ds -> forall t, t ∈ D -> t.length <= w) (hq1 : 1 <= q) (hq : Ds.length + 1 <= q ^ (k + 1))
    (hc : 1 <= q * (w * 4 * 2) * 2 * (2 * (k0 + s)))
    (hd : 2 * (q * (w * 4 * 2) * 2 * (2 * (k0 + s))) <= d) :
    (leafPairsQ h k fuel Ds s (VK (k0 + s + d) (k0 + s))).length * 2 ^ s <= cR (k0 + s + d) (k0 + s) := by
  obtain ⟨R, hR1, hR2⟩ := exR k s
  have hb := leaf_countQ h hh k fuel Ds (k0 + s + d) k0 s w R hcs hn hw hR2
  have hr := cr_ratio (k0 + s + d) d s k0 (Nat.le_refl _)
  have hM : (Ds.length + 1) ^ R <= q ^ s :=
    Nat.le_trans (bound_M Ds.length q k hq R) (pow_mono q hq1 _ _ hR1)
  have h1 := Nat.mul_le_mul_right (d ^ s) hb
  rw [r1] at h1
  have h2 := Nat.mul_le_mul_left ((Ds.length + 1) ^ R * (w * 4 * 2) ^ s * 2 ^ s) hr
  have h3 := Nat.mul_le_mul_right ((2 * (k0 + s)) ^ s * cR (k0 + s + d) (k0 + s))
    (Nat.mul_le_mul_right (2 ^ s) (Nat.mul_le_mul_right ((w * 4 * 2) ^ s) hM))
  rw [r2 (q ^ s) ((w * 4 * 2) ^ s) (2 ^ s) ((2 * (k0 + s)) ^ s) (cR (k0 + s + d) (k0 + s))] at h3
  rw [← mul_pow', ← mul_pow', ← mul_pow'] at h3
  have h4 := Nat.le_trans h1 (Nat.le_trans h2 h3)
  refine halve _ _ (q * (w * 4 * 2) * 2 * (2 * (k0 + s))) s hc ?_
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Found.Pnp101.pow_le hd s)) h4

/-- All leaves up to depth S, against all restrictions with l stars: at most 2 cR (l+d) l. -/
theorem leaf_avgQ (h : (Nat -> Option Bool) -> DT) (hh : forall sigma, Exists fun c => h sigma = .leaf c)
    (k fuel : Nat) (Ds : List DNF) (l d w q : Nat) (hcs : forall D, D ∈ Ds -> forall t, t ∈ D -> Cst t)
    (hn : forall D, D ∈ Ds -> forall t : Term, t ∈ D -> forall u, u ∈ vs t -> u < l + d)
    (hw : forall D, D ∈ Ds -> forall t, t ∈ D -> t.length <= w) (hq1 : 1 <= q) (hq : Ds.length + 1 <= q ^ (k + 1))
    (hc : 1 <= q * (w * 4 * 2) * 2 * (2 * l))
    (hd : 2 * (q * (w * 4 * 2) * 2 * (2 * l)) <= d) (S : Nat) (hS : S <= l) :
    sumTo (fun s => (leafPairsQ h k fuel Ds s (VK (l + d) l)).length) S * 2 ^ S + cR (l + d) l <=
      cR (l + d) l * 2 ^ (S + 1) := by
  refine geo_sumB _ _ S (fun s hs => ?_)
  obtain ⟨k0, hk⟩ := Nat.le.dest (Nat.le_trans hs hS)
  have e : k0 + s = l := (Nat.add_comm k0 s).trans hk
  subst e
  exact leaf_sQ h hh k fuel Ds k0 s d w q hcs hn hw hq1 hq hc hd

end Found.Pnp589

#print axioms Found.Pnp589.exR
#print axioms Found.Pnp589.r0
#print axioms Found.Pnp589.pow_add'
#print axioms Found.Pnp589.one_pow'
#print axioms Found.Pnp589.pow_mono
#print axioms Found.Pnp589.bound_M
#print axioms Found.Pnp589.r1
#print axioms Found.Pnp589.r2
#print axioms Found.Pnp589.leaf_sQ
#print axioms Found.Pnp589.leaf_avgQ
