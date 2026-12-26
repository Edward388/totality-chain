/-
  T330 piece 2874. found/Pnp2874 -- cell 3, step C2b-3c: the zeta pass of lib/acc AccZetaTree as a list.
  The register machine keeps the table as a list of entries. flat lists the leaves of a tree from left to right.
  For full trees of the same depth the pointwise sum is the entrywise sum of the lists (flat_add), and the zeta pass on
  a node is the list rule  flat (zeta (node a b)) = Z ++ zipAdd Z (flat (zeta b))  with Z = flat (zeta a)
  (flat_zeta_node). So one level of the zeta pass is: copy the left half, add it entrywise into the right half.
    * flat, zipAdd, len_flat, flat_add, flat_zeta_node.
  CIC dependence: none.
-/
import lib.acc.AccZetaTree
namespace Found.Pnp2874
set_option autoImplicit false
open LibAccZetaTree (BT Full get addT zeta lft rgt full_zeta)

def flat : BT -> List Nat
  | .leaf v => [v]
  | .node a b => flat a ++ flat b

def zipAdd : List Nat -> List Nat -> List Nat
  | [], _ => []
  | a :: as, [] => a :: zipAdd as []
  | a :: as, b :: bs => (a + b) :: zipAdd as bs

theorem len_app : forall (a b : List Nat), (a ++ b).length = a.length + b.length
  | [], b => (Nat.zero_add b.length).symm
  | _ :: a, b => by
    show (a ++ b).length + 1 = (a.length + 1) + b.length
    rw [len_app a b, Nat.add_right_comm]

theorem len_flat : forall (k : Nat) (t : BT), Full k t -> (flat t).length = 2 ^ k
  | 0, .leaf _, _ => rfl
  | 0, .node _ _, h => nomatch h
  | _ + 1, .leaf _, h => nomatch h
  | k + 1, .node a b, h => by
    show (flat a ++ flat b).length = 2 ^ (k + 1)
    rw [len_app, len_flat k a h.1, len_flat k b h.2, Nat.pow_succ, Nat.mul_two]

theorem zip_app : forall (a1 b1 : List Nat) (a2 b2 : List Nat), a1.length = b1.length ->
    zipAdd (a1 ++ a2) (b1 ++ b2) = zipAdd a1 b1 ++ zipAdd a2 b2
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => nomatch h
  | _ :: _, [], _, _, h => nomatch h
  | a :: a1, b :: b1, a2, b2, h => congrArg (List.cons (a + b)) (zip_app a1 b1 a2 b2 (Nat.succ.inj h))

theorem flat_add : forall (k : Nat) (u w : BT), Full k u -> Full k w -> flat (addT u w) = zipAdd (flat u) (flat w)
  | 0, .leaf _, .leaf _, _, _ => rfl
  | 0, .leaf _, .node _ _, _, h => nomatch h
  | 0, .node _ _, _, h, _ => nomatch h
  | _ + 1, .leaf _, _, h, _ => nomatch h
  | _ + 1, .node _ _, .leaf _, _, h => nomatch h
  | k + 1, .node a b, .node c d, h1, h2 => by
    show flat (addT a c) ++ flat (addT b d) = zipAdd (flat a ++ flat b) (flat c ++ flat d)
    rw [flat_add k a c h1.1 h2.1, flat_add k b d h1.2 h2.2,
      zip_app (flat a) (flat c) (flat b) (flat d) ((len_flat k a h1.1).trans (len_flat k c h2.1).symm)]

/-- **One level of the zeta pass on lists.** -/
theorem flat_zeta_node (k : Nat) (a b : BT) (ha : Full k a) (hb : Full k b) :
    flat (zeta (.node a b)) = flat (zeta a) ++ zipAdd (flat (zeta a)) (flat (zeta b)) := by
  show flat (zeta a) ++ flat (addT (zeta a) (zeta b)) = _
  rw [flat_add k (zeta a) (zeta b) (full_zeta k a ha) (full_zeta k b hb)]

end Found.Pnp2874

#print axioms Found.Pnp2874.len_app
#print axioms Found.Pnp2874.len_flat
#print axioms Found.Pnp2874.zip_app
#print axioms Found.Pnp2874.flat_add
#print axioms Found.Pnp2874.flat_zeta_node
