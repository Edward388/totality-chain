/-
  T330 piece 424. found/Pnp424 -- the size of a grafted tree (route W, algorithmic side: the cost
  of counting on a restriction tree).

  A binary tree with L leaves has 2L - 1 nodes (nodes_lv), so the counting of Pnp422 makes fewer
  than twice as many calls as the tree has leaves. Grafting trees with at most B leaves onto a
  restriction tree with L leaves gives at most L * B leaves (lv_graft), since a query of a fixed
  variable keeps only one branch.
    * lv;
    * nodes_lv, lv_pos, lv_graft.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp423

namespace Found.Pnp424

open Found.Pnp327 (upd)
open Found.Pnp339 (DT)
open Found.Pnp422 (nodes)
open Found.Pnp423 (graft)

/-- The number of leaves. -/
def lv : DT -> Nat
  | .leaf _ => 1
  | .node _ l t => lv l + lv t

theorem nodes_lv : forall T : DT, nodes T + 1 = 2 * lv T
  | .leaf _ => rfl
  | .node _ l t => by
    show nodes l + nodes t + 1 + 1 = 2 * (lv l + lv t)
    rw [Found.Owf10.mul_comm' 2 (lv l + lv t), Found.Owf3.add_mul', Found.Owf10.mul_comm' (lv l) 2,
      Found.Owf10.mul_comm' (lv t) 2, <- nodes_lv l, <- nodes_lv t]
    exact congrArg Nat.succ (Nat.succ_add (nodes l) (nodes t)).symm

theorem lv_pos : forall T : DT, 1 <= lv T
  | .leaf _ => Nat.le_refl 1
  | .node _ l _ => Nat.le_trans (lv_pos l) (Nat.le_add_right _ _)

theorem lv_graft (f : (Nat -> Option Bool) -> DT) (B : Nat) (hB : forall sigma, lv (f sigma) <= B) :
    forall (T : DT) (rho : Nat -> Option Bool), lv (graft f T rho) <= lv T * B
  | .leaf _, rho => Nat.le_trans (hB rho) (Nat.le_of_eq (Nat.one_mul B).symm)
  | .node v l t, rho => by
    have hl := lv_graft f B hB l
    have ht := lv_graft f B hB t
    have e2 : lv (DT.node v l t) * B = lv l * B + lv t * B := Found.Owf3.add_mul' (lv l) (lv t) B
    rw [e2]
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
        exact Nat.le_trans (ht rho) (Nat.le_add_left _ _)
      | false =>
        have g : graft f (.node v l t) rho = graft f l rho := by
          show (match rho v with
            | some true => graft f t rho
            | some false => graft f l rho
            | none => DT.node v (graft f l (upd rho v false)) (graft f t (upd rho v true))) = _
          rw [e]
        rw [g]
        exact Nat.le_trans (hl rho) (Nat.le_add_right _ _)
    | none =>
      have g : graft f (.node v l t) rho = .node v (graft f l (upd rho v false)) (graft f t (upd rho v true)) := by
        show (match rho v with
          | some true => graft f t rho
          | some false => graft f l rho
          | none => DT.node v (graft f l (upd rho v false)) (graft f t (upd rho v true))) = _
        rw [e]
      rw [g]
      exact Nat.add_le_add (hl _) (ht _)

end Found.Pnp424

#print axioms Found.Pnp424.nodes_lv
#print axioms Found.Pnp424.lv_pos
#print axioms Found.Pnp424.lv_graft
