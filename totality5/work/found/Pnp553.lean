/-
  T330 piece 553. found/Pnp553 -- the size of a grafted tree (route W, algorithmic side: the work
  of counting on the adaptive partial tree of Pnp551 is one call per node).

  If every tree f sigma grafted below rho has fewer than B nodes, then grafting f into a tree T of
  height h gives fewer than 2^h B nodes (nodes_graft):
      nodes (graft f T rho) + 1 <= 2 ^ (ht T) * B.
  A skipped DNF (height at most k) adds nothing, and a grafted one multiplies by 2^(ht), so for the
  adaptive tree the work is bounded by the product of 2^(ht) over the grafted DNFs; when every DNF
  is skipped the tree is the end tree (seqK_skip).
    * one_mul', dbl_mul, nodes_graft, seqK_skip.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp552
import lib.Semi

namespace Found.Pnp553

open Found.Pnp327 (upd)
open Found.Pnp335 (Ext)
open Found.Pnp337 (DNF)
open Found.Pnp339 (DT ct)
open Found.Pnp422 (nodes ht mx le_mx_l le_mx_r pow2_mono)
open Found.Pnp423 (graft ext_trans ext_upd)
open Found.Pnp551 (stepK seqK)

theorem one_mul' : forall c : Nat, 1 * c = c
  | 0 => rfl
  | c + 1 => congrArg Nat.succ (one_mul' c)

theorem dbl_mul (X B : Nat) : X * 2 * B = X * B + X * B := by lib_nat

theorem le_pow_node (a b B : Nat) (h : a <= b) : 2 ^ a * B <= 2 ^ (b + 1) * B :=
  Nat.mul_le_mul_right B (pow2_mono a (b + 1) (Nat.le_trans h (Nat.le_succ b)))

/-- Grafting trees of fewer than B nodes into a tree of height h gives fewer than 2^h B nodes. -/
theorem nodes_graft (f : (Nat -> Option Bool) -> DT) (B : Nat) :
    forall (T : DT) (rho : Nat -> Option Bool), (forall sigma, Ext rho sigma -> nodes (f sigma) + 1 <= B) ->
      nodes (graft f T rho) + 1 <= 2 ^ (ht T) * B
  | .leaf _, rho, H => by
    show nodes (f rho) + 1 <= 1 * B
    rw [one_mul' B]
    exact H rho (fun _ _ h => h)
  | .node v l t, rho, H => by
    cases e : rho v with
    | some b =>
      cases b with
      | true =>
        have g : graft f (.node v l t) rho = graft f t rho := by
          show (match rho v with
            | some true => graft f t rho
            | some false => graft f l rho
            | none => DT.node v (graft f l (upd rho v false)) (graft f t (upd rho v true))) = _
          rw [e]
        rw [g]
        exact Nat.le_trans (nodes_graft f B t rho H) (le_pow_node (ht t) (mx (ht l) (ht t)) B (le_mx_r _ _))
      | false =>
        have g : graft f (.node v l t) rho = graft f l rho := by
          show (match rho v with
            | some true => graft f t rho
            | some false => graft f l rho
            | none => DT.node v (graft f l (upd rho v false)) (graft f t (upd rho v true))) = _
          rw [e]
        rw [g]
        exact Nat.le_trans (nodes_graft f B l rho H) (le_pow_node (ht l) (mx (ht l) (ht t)) B (le_mx_l _ _))
    | none =>
      have g : graft f (.node v l t) rho = .node v (graft f l (upd rho v false)) (graft f t (upd rho v true)) := by
        show (match rho v with
          | some true => graft f t rho
          | some false => graft f l rho
          | none => DT.node v (graft f l (upd rho v false)) (graft f t (upd rho v true))) = _
        rw [e]
      rw [g]
      have hl : nodes (graft f l (upd rho v false)) + 1 <= 2 ^ (mx (ht l) (ht t)) * B :=
        Nat.le_trans (nodes_graft f B l (upd rho v false) (fun s hs => H s (ext_trans _ _ _ (ext_upd rho v false e) hs)))
          (Nat.mul_le_mul_right B (pow2_mono _ _ (le_mx_l _ _)))
      have hr : nodes (graft f t (upd rho v true)) + 1 <= 2 ^ (mx (ht l) (ht t)) * B :=
        Nat.le_trans (nodes_graft f B t (upd rho v true) (fun s hs => H s (ext_trans _ _ _ (ext_upd rho v true e) hs)))
          (Nat.mul_le_mul_right B (pow2_mono _ _ (le_mx_r _ _)))
      show nodes (graft f l (upd rho v false)) + nodes (graft f t (upd rho v true)) + 1 + 1
        <= 2 ^ (mx (ht l) (ht t)) * 2 * B
      rw [dbl_mul]
      refine Nat.le_trans ?_ (Nat.add_le_add hl hr)
      exact Nat.le_of_eq (congrArg Nat.succ (Nat.succ_add _ _).symm)

/-- With every DNF short at rho, the adaptive tree is the end tree. -/
theorem seqK_skip (h : (Nat -> Option Bool) -> DT) (k : Nat) (rho : Nat -> Option Bool) :
    forall Ds : List DNF, (forall D, D ∈ Ds -> Nat.ble (ht (ct D rho)) k = true) -> seqK h k Ds rho = h rho
  | [], _ => rfl
  | D :: Ds, H => by
    show stepK (Nat.ble (ht (ct D rho)) k) (seqK h k Ds rho) (graft (seqK h k Ds) (ct D rho) rho) = h rho
    rw [H D (List.Mem.head _)]
    exact seqK_skip h k rho Ds (fun D' hD' => H D' (List.Mem.tail _ hD'))

end Found.Pnp553

#print axioms Found.Pnp553.one_mul'
#print axioms Found.Pnp553.dbl_mul
#print axioms Found.Pnp553.le_pow_node
#print axioms Found.Pnp553.nodes_graft
#print axioms Found.Pnp553.seqK_skip
