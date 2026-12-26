/-
  T330 piece 2990. found/Pnp2990 -- cell 3, step C3-7 (s3, TL5e): leaf lists of the zeta trees of window 4.
  A full tree of LibAccZetaTree is stored as the list of its leaves, left to right (lv). Two full trees of the same
  depth have leaf lists of the same length (len_lv), so the pointwise sum of window 4 (LibAccZetaTree.addT) is zipS
  on leaf lists (lv_add), and one zeta level is "left block, then left plus right" (lv_zeta_node).
    * lv, len_app, len_lv, zip_app, lv_add, lv_zeta_node.
  CIC dependence: none.
-/
import found.Pnp2989
import lib.acc.AccZetaTree
namespace Found.Pnp2990
set_option autoImplicit false
open Found.Pnp2989

/-- the leaves of a tree, left to right. -/
def lv : LibAccZetaTree.BT -> List Nat
  | .leaf v => [v]
  | .node a b => lv a ++ lv b

theorem len_app (a b : List Nat) : (a ++ b).length = a.length + b.length := by
  induction a with
  | nil => exact (Nat.zero_add _).symm
  | cons x a ih =>
    show (a ++ b).length + 1 = (a.length + 1) + b.length
    rw [ih, Nat.add_right_comm]

theorem len_lv : forall (k : Nat) (u w : LibAccZetaTree.BT), LibAccZetaTree.Full k u -> LibAccZetaTree.Full k w ->
    (lv u).length = (lv w).length
  | 0, .leaf _, .leaf _, _, _ => rfl
  | 0, .leaf _, .node _ _, _, h => nomatch h
  | 0, .node _ _, _, h, _ => nomatch h
  | _ + 1, .leaf _, _, h, _ => nomatch h
  | _ + 1, .node _ _, .leaf _, _, h => nomatch h
  | k + 1, .node a b, .node c d, h1, h2 => by
    show (lv a ++ lv b).length = (lv c ++ lv d).length
    rw [len_app, len_app, len_lv k a c h1.1 h2.1, len_lv k b d h1.2 h2.2]

theorem zip_app : forall (la lc lb ld : List Nat), la.length = lc.length -> zipS (la ++ lb) (lc ++ ld) = zipS la lc ++ zipS lb ld
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => Nat.noConfusion h
  | _ :: _, [], _, _, h => Nat.noConfusion h
  | x :: la, y :: lc, lb, ld, h => by
    show (x + y) :: zipS (la ++ lb) (lc ++ ld) = (x + y) :: (zipS la lc ++ zipS lb ld)
    rw [zip_app la lc lb ld (Nat.succ.inj h)]

/-- **the pointwise sum on leaf lists.** -/
theorem lv_add : forall (k : Nat) (u w : LibAccZetaTree.BT), LibAccZetaTree.Full k u -> LibAccZetaTree.Full k w ->
    lv (LibAccZetaTree.addT u w) = zipS (lv u) (lv w)
  | 0, .leaf _, .leaf _, _, _ => rfl
  | 0, .leaf _, .node _ _, _, h => nomatch h
  | 0, .node _ _, _, h, _ => nomatch h
  | _ + 1, .leaf _, _, h, _ => nomatch h
  | _ + 1, .node _ _, .leaf _, _, h => nomatch h
  | k + 1, .node a b, .node c d, h1, h2 => by
    show lv (LibAccZetaTree.addT a c) ++ lv (LibAccZetaTree.addT b d) = zipS (lv a ++ lv b) (lv c ++ lv d)
    rw [lv_add k a c h1.1 h2.1, lv_add k b d h1.2 h2.2, zip_app _ _ _ _ (len_lv k a c h1.1 h2.1)]

/-- **one zeta level on leaf lists.** -/
theorem lv_zeta_node (k : Nat) (a b : LibAccZetaTree.BT) (ha : LibAccZetaTree.Full k a) (hb : LibAccZetaTree.Full k b) :
    lv (LibAccZetaTree.zeta (.node a b)) = lv (LibAccZetaTree.zeta a) ++ zipS (lv (LibAccZetaTree.zeta a)) (lv (LibAccZetaTree.zeta b)) := by
  show lv (LibAccZetaTree.zeta a) ++ lv (LibAccZetaTree.addT (LibAccZetaTree.zeta a) (LibAccZetaTree.zeta b)) = _
  rw [lv_add k _ _ (LibAccZetaTree.full_zeta k a ha) (LibAccZetaTree.full_zeta k b hb)]

end Found.Pnp2990

#print axioms Found.Pnp2990.len_app
#print axioms Found.Pnp2990.len_lv
#print axioms Found.Pnp2990.zip_app
#print axioms Found.Pnp2990.lv_add
#print axioms Found.Pnp2990.lv_zeta_node
