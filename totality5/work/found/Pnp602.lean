/-
  T330 piece 602. found/Pnp602 -- the chosen star set has few leaves for every number of stars
  (route W, algorithmic side: Pnp596.star_leaves, with the case of no stars added, so that the
  bound holds at every recursive call of the counting algorithm).

  Every tree has a root-to-leaf path (fullP_ex), so a tree all of whose paths are empty has exactly
  one (one_leaf). With no stars every IMP-style tree is a single leaf (Pnp594.path_len), so the 2^d
  restrictions of a star set of UM 0 d have 2^d leaves in all (star_leaves0). Together with
  Pnp596.star_leaves, for widths at most w >= 1, m + 1 <= q^(k+1) and 64 q w l <= d,
      totL (gV d (selQ ...)) <= 2 * 2^d                                       (star_leavesG)
  for every l, including l = 0.
    * fullP_ex, one_leaf, totL_ones, len_gV, star_leaves0, one_le_mul, star_leavesG.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp601
import found.Pnp596

namespace Found.Pnp602

open Found.Pnp337 (Term DNF)
open Found.Pnp339 (DT vs)
open Found.Pnp350 (Cst)
open Found.Pnp365 (get)
open Found.Pnp368 (len_map)
open Found.Pnp369 (mem_map_inv)
open Found.Pnp439 (BL len_bl p2_pow)
open Found.Pnp446 (fullP)
open Found.Pnp471 (UM fill_vk)
open Found.Pnp472 (bl_len)
open Found.Pnp572 (seqQ)
open Found.Pnp594 (totL path_len)
open Found.Pnp596 (gV selQ selQ_mem star_leaves)

theorem fullP_ex : forall T : DT, Exists fun p => p ∈ fullP T
  | .leaf _ => ⟨[], List.Mem.head _⟩
  | .node v l _ => by
    obtain ⟨p, hp⟩ := fullP_ex l
    exact ⟨(v, false) :: p, Found.Pnp362.mem_app_l _ _ (Found.Pnp385.mem_map' (List.cons (v, false)) p _ hp)⟩

theorem one_leaf : forall T : DT, (forall p, p ∈ fullP T -> p.length <= 0) -> (fullP T).length = 1
  | .leaf _, _ => rfl
  | .node v l _, h => by
    obtain ⟨p, hp⟩ := fullP_ex l
    have h1 := h ((v, false) :: p) (Found.Pnp362.mem_app_l _ _ (Found.Pnp385.mem_map' (List.cons (v, false)) p _ hp))
    exact absurd h1 (Nat.not_succ_le_zero _)

theorem totL_ones (h : (Nat -> Option Bool) -> DT) (k fuel : Nat) (Ds : List DNF) :
    forall V : List (List (Option Bool)), (forall v, v ∈ V -> (fullP (seqQ h k fuel Ds (get v))).length = 1) ->
      totL h k fuel Ds V = V.length
  | [], _ => rfl
  | v :: V, H => by
    show (fullP (seqQ h k fuel Ds (get v))).length + totL h k fuel Ds V = V.length + 1
    rw [H v (List.Mem.head V), totL_ones h k fuel Ds V (fun w hw => H w (List.Mem.tail v hw))]
    exact Nat.add_comm 1 V.length

theorem len_gV (d : Nat) (u : List Bool) : (gV d u).length = 2 ^ d := by
  show ((BL d).map (Found.Pnp471.fill u)).length = 2 ^ d
  rw [len_map, len_bl, p2_pow]

/-- With no stars every IMP-style tree is one leaf: 2^d leaves in all. -/
theorem star_leaves0 (h : (Nat -> Option Bool) -> DT) (hh : forall sigma, Exists fun c => h sigma = .leaf c)
    (k fuel : Nat) (Ds : List DNF) (d : Nat) (hcs : forall D, D ∈ Ds -> forall t, t ∈ D -> Cst t)
    (hn : forall D, D ∈ Ds -> forall t : Term, t ∈ D -> forall u, u ∈ vs t -> u < 0 + d)
    (u : List Bool) (hu : u ∈ UM 0 d) : totL h k fuel Ds (gV d u) = 2 ^ d := by
  rw [totL_ones h k fuel Ds (gV d u) (fun v hv => ?_), len_gV]
  obtain ⟨bs, hbs, ev⟩ := mem_map_inv _ _ v hv
  have hvk := fill_vk 0 d u bs hu (bl_len d bs hbs)
  rw [← ev] at hvk
  exact one_leaf _ (fun p hp => path_len h hh k fuel Ds (0 + d) 0 hcs hn v hvk p hp)

theorem one_le_mul (a b : Nat) (ha : 1 <= a) (hb : 1 <= b) : 1 <= a * b := Nat.mul_le_mul ha hb

/-- The chosen star set has at most 2 * 2^d leaves, for every number of stars. -/
theorem star_leavesG (h : (Nat -> Option Bool) -> DT) (hh : forall sigma, Exists fun c => h sigma = .leaf c)
    (k fuel : Nat) (Ds : List DNF) (l d w q : Nat) (hcs : forall D, D ∈ Ds -> forall t, t ∈ D -> Cst t)
    (hn : forall D, D ∈ Ds -> forall t : Term, t ∈ D -> forall u, u ∈ vs t -> u < l + d)
    (hw : forall D, D ∈ Ds -> forall t, t ∈ D -> t.length <= w) (hw1 : 1 <= w) (hq1 : 1 <= q)
    (hq : Ds.length + 1 <= q ^ (k + 1)) (hd : 2 * (q * (w * 4 * 2) * 2 * (2 * l)) <= d) :
    totL h k fuel Ds (gV d (selQ h k fuel Ds l d)) <= 2 * 2 ^ d := by
  cases l with
  | zero =>
    rw [star_leaves0 h hh k fuel Ds d hcs hn _ (selQ_mem h k fuel Ds 0 d)]
    exact Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul_right _ (Nat.le_succ 1))
  | succ l' =>
    refine star_leaves h hh k fuel Ds (l' + 1) d w q hcs hn hw hq1 hq ?_ hd
    refine one_le_mul _ _ (one_le_mul _ _ (one_le_mul _ _ hq1 (one_le_mul _ _ (one_le_mul _ _ hw1 ?_) ?_)) ?_) ?_
    · exact Nat.succ_le_succ (Nat.zero_le 3)
    · exact Nat.succ_le_succ (Nat.zero_le 1)
    · exact Nat.succ_le_succ (Nat.zero_le 1)
    · exact one_le_mul _ _ (Nat.succ_le_succ (Nat.zero_le 1)) (Nat.succ_le_succ (Nat.zero_le l'))

end Found.Pnp602

#print axioms Found.Pnp602.fullP_ex
#print axioms Found.Pnp602.one_leaf
#print axioms Found.Pnp602.totL_ones
#print axioms Found.Pnp602.len_gV
#print axioms Found.Pnp602.star_leaves0
#print axioms Found.Pnp602.one_le_mul
#print axioms Found.Pnp602.star_leavesG
