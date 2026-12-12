/-
  T330 piece 531. found/Pnp531 -- the total number of regions without the subsequence factor
  (route W, algorithmic side: Impagliazzo, Matthews and Paturi 2012, Lemma 3.3; the union over the
  targeted subsequences, (m+1)^s for paths of length s (Pnp442.cnt_le), is absorbed into the ratio
  when the restriction fixes enough variables).

  For each path length s the regions number at most cnt(m, s) cR (16 w l / d)^s (Pnp450.region_ratio
  with t = s, which always satisfies s < (k+1)(s+1)), and cnt(m, s) <= (m+1)^s, so with
  A = 16 (m+1) w l, 1 <= A and 2 A <= d the parts halve (Pnp453.ratio_half) and
      #L <= 2 cR (l+d) l                                                          (regions_totalP)
  for any list L without repetitions of regions of restrictions with l stars,
  that is, on average at most two regions per restriction, independent of the number m of DNFs.
    * st_lt, a3, a4, regions_totalP.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp530

namespace Found.Pnp531

open Found.Pnp337 (Term DNF)
open Found.Pnp339 (vs)
open Found.Pnp350 (Cst)
open Found.Pnp369 (cR)
open Found.Pnp373 (filtB mem_filtB nodup_filtB)
open Found.Pnp374 (mul_pow')
open Found.Pnp442 (cnt cnt_le)
open Found.Pnp450 (region_ratio)
open Found.Pnp453 (ratio_half geom_total)
open Found.Pnp365 (get)
open Found.Pnp368 (NodupB)
open Found.Pnp369 (VK)
open Found.Pnp446 (regs)
open Found.Pnp449 (eqTR)
open Found.Pnp454 (len_le_split path_le)

theorem st_lt (k s : Nat) : s < (k + 1) * (s + 1) :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_self s) (Nat.le_trans (Nat.le_of_eq (Nat.one_mul (s + 1)).symm)
    (Nat.mul_le_mul_right (s + 1) (Nat.succ_le_succ (Nat.zero_le k))))

theorem a3 (m w l : Nat) : (m + 1) * (16 * w * l) = 16 * (m + 1) * w * l := by lib_nat
theorem a4 (P C Q : Nat) : P * (C * Q) = C * (P * Q) := by lib_nat

theorem regions_totalP (Ds : List DNF) (k l d w : Nat)
    (hA : 1 <= 16 * (Ds.length + 1) * w * l) (h2 : 2 * (16 * (Ds.length + 1) * w * l) <= d)
    (hcs : forall D, D ∈ Ds -> forall tm, tm ∈ D -> Cst tm)
    (hn : forall D, D ∈ Ds -> forall tm : Term, tm ∈ D -> forall u, u ∈ vs tm -> u < l + d)
    (hw : forall D, D ∈ Ds -> forall tm, tm ∈ D -> tm.length <= w)
    (L : List ((List (Option Bool) × List (Nat × Bool)) × List Bool)) (hnd : NodupB eqTR L)
    (hmem : forall x, x ∈ L -> x.1.1 ∈ VK (l + d) l /\ (x.1.2, x.2) ∈ regs k Ds (get x.1.1)) :
    L.length <= 2 * cR (l + d) l := by
  have hle : forall x, x ∈ L -> x.1.2.length <= l := fun x hx => by
    have hm := hmem x hx
    exact path_le Ds k (l + d) l hcs hn x.1.1 hm.1 (x.1.2, x.2) hm.2
  rw [len_le_split (fun x => x.1.2.length) l _ hle]
  refine geom_total _ _ l (fun s hs => ?_)
  obtain ⟨k0, hk0⟩ := Nat.le.dest hs
  have e1 : l + d = k0 + s + d := by rw [← hk0, Nat.add_comm s k0]
  have e2 : l = k0 + s := by rw [← hk0, Nat.add_comm s k0]
  have hr := region_ratio Ds k0 s d w k s (st_lt k s) hcs (by rw [← e1]; exact hn) hw
    (filtB (fun x => Nat.beq x.1.2.length s) L)
    (nodup_filtB _ _ _ hnd) (fun x hx => by
      have hm := mem_filtB _ _ x hx
      have hm2 := hmem x hm.1
      refine ⟨?_, hm2.2, Found.Pnp329.beq_eq _ _ hm.2⟩
      have h0 := hm2.1
      rw [e1, e2] at h0
      exact h0)
  rw [← e2] at hr
  have hr2 : (filtB (fun x => Nat.beq x.1.2.length s) L).length * d ^ s <=
      cR (l + d) l * (16 * (Ds.length + 1) * w * l) ^ s := by
    refine Nat.le_trans hr ?_
    rw [← a3, mul_pow' (Ds.length + 1) (16 * w * l) s]
    have hc := Nat.mul_le_mul_right (cR (l + d) l * (16 * w * l) ^ s) (cnt_le Ds.length s)
    exact Nat.le_trans hc (Nat.le_of_eq (a4 _ _ _))
  exact ratio_half _ _ _ d s hA h2 hr2

end Found.Pnp531

#print axioms Found.Pnp531.st_lt
#print axioms Found.Pnp531.a3
#print axioms Found.Pnp531.a4
#print axioms Found.Pnp531.regions_totalP
