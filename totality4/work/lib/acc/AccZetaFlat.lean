/-
  lib/acc/AccZetaFlat.lean — T46 shared library, P vs NP cell 5' (round 931, for window 5's 14:57 request). **Yates' pass
  on the flattened leaf list.** flat lists the leaves of a BT left to right; for a full tree of depth k the list has
  2^k entries (len_flat), the path p (first bit = most significant) sits at index idx k p (get_flat), the pass works
  layer by layer as A ++ (A + B) on lists (flat_zeta_node, flat_add), and the entry at idx k p of the flattened pass
  is the sum below p (zeta_flat). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccZetaTree
namespace LibAccZetaFlat
set_option autoImplicit false
open LibAccZetaTree (BT Full get sub addT zeta lft rgt full_add full_zeta zeta_get)

/-- leaves, left to right. -/
def flat : BT → List Nat
  | .leaf v => [v]
  | .node a b => flat a ++ flat b

/-- pointwise sum of two lists. -/
def addL : List Nat → List Nat → List Nat
  | [], _ => []
  | x :: xs, [] => x :: addL xs []
  | x :: xs, y :: ys => (x + y) :: addL xs ys

/-- length. -/
def lenN : List Nat → Nat
  | [] => 0
  | _ :: xs => lenN xs + 1

def lenB : List Bool → Nat
  | [] => 0
  | _ :: xs => lenB xs + 1

/-- entry at i (0 past the end). -/
def nthD : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, i + 1 => nthD xs i

/-- index of a path of length k, first bit most significant. -/
def idx : Nat → List Bool → Nat
  | _, [] => 0
  | 0, _ :: _ => 0
  | k + 1, b :: p => cond b (2 ^ k) 0 + idx k p

theorem lenN_app : ∀ A B : List Nat, lenN (A ++ B) = lenN A + lenN B
  | [], B => (Nat.zero_add _).symm
  | _ :: A, B => by
    show lenN (A ++ B) + 1 = lenN A + 1 + lenN B
    rw [lenN_app A B, Nat.add_right_comm]

theorem pow_two_succ (k : Nat) : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
  rw [Nat.pow_succ, Nat.mul_two]

theorem len_flat : ∀ k (t : BT), Full k t → lenN (flat t) = 2 ^ k
  | 0, .leaf _, _ => rfl
  | 0, .node _ _, h => nomatch h
  | _ + 1, .leaf _, h => nomatch h
  | k + 1, .node a b, ⟨h1, h2⟩ => by
    show lenN (flat a ++ flat b) = 2 ^ (k + 1)
    rw [lenN_app, len_flat k a h1, len_flat k b h2, pow_two_succ]

theorem nth_app_l : ∀ (A B : List Nat) (i : Nat), i < lenN A → nthD (A ++ B) i = nthD A i
  | [], _, i, h => absurd h (Nat.not_lt_zero i)
  | _ :: _, _, 0, _ => rfl
  | _ :: A, B, i + 1, h => nth_app_l A B i (Nat.lt_of_succ_lt_succ h)

theorem nth_app_r : ∀ (A B : List Nat) (j : Nat), nthD (A ++ B) (lenN A + j) = nthD B j
  | [], B, j => by show nthD B (0 + j) = nthD B j; rw [Nat.zero_add]
  | x :: A, B, j => by
    show nthD (x :: (A ++ B)) (lenN A + 1 + j) = nthD B j
    rw [Nat.add_right_comm]
    exact nth_app_r A B j

theorem idx_lt : ∀ k (p : List Bool), lenB p = k → idx k p < 2 ^ k
  | 0, [], _ => Nat.zero_lt_one
  | 0, _ :: p, h => Nat.noConfusion h
  | k + 1, [], h => Nat.noConfusion h
  | k + 1, b :: p, h => by
    have hp : lenB p = k := Nat.succ.inj h
    have q := idx_lt k p hp
    show cond b (2 ^ k) 0 + idx k p < 2 ^ (k + 1)
    rw [pow_two_succ]
    cases b
    · show 0 + idx k p < 2 ^ k + 2 ^ k
      rw [Nat.zero_add]; exact Nat.lt_of_lt_of_le q (Nat.le_add_right _ _)
    · exact Nat.add_lt_add_left q (2 ^ k)

/-- **The path p of a full tree sits at index idx k p of its leaf list.** -/
theorem get_flat : ∀ k (t : BT), Full k t → ∀ p, lenB p = k → nthD (flat t) (idx k p) = get t p
  | 0, .leaf _, _, [], _ => rfl
  | 0, _, _, _ :: p, h => Nat.noConfusion h
  | 0, .node _ _, h, [], _ => nomatch h
  | _ + 1, .leaf _, h, _, _ => nomatch h
  | k + 1, .node _ _, _, [], h => Nat.noConfusion h
  | k + 1, .node a b, ⟨h1, h2⟩, false :: p, h => by
    have hp : lenB p = k := Nat.succ.inj h
    show nthD (flat a ++ flat b) (0 + idx k p) = get a p
    rw [Nat.zero_add, nth_app_l _ _ _ (by rw [len_flat k a h1]; exact idx_lt k p hp)]
    exact get_flat k a h1 p hp
  | k + 1, .node a b, ⟨h1, h2⟩, true :: p, h => by
    have hp : lenB p = k := Nat.succ.inj h
    show nthD (flat a ++ flat b) (2 ^ k + idx k p) = get b p
    rw [← len_flat k a h1, nth_app_r]
    exact get_flat k b h2 p hp

/-- **Pointwise sum of trees is pointwise sum of leaf lists.** -/
theorem flat_add : ∀ k (u w : BT), Full k u → Full k w → flat (addT u w) = addL (flat u) (flat w)
  | 0, .leaf _, .leaf _, _, _ => rfl
  | 0, .leaf _, .node _ _, _, h => nomatch h
  | 0, .node _ _, _, h, _ => nomatch h
  | _ + 1, .leaf _, _, h, _ => nomatch h
  | _ + 1, .node _ _, .leaf _, _, h => nomatch h
  | k + 1, .node a b, .node c d, ⟨h1, h2⟩, ⟨h3, h4⟩ => by
    show flat (addT a c) ++ flat (addT b d) = addL (flat a ++ flat b) (flat c ++ flat d)
    rw [flat_add k a c h1 h3, flat_add k b d h2 h4]
    exact (addL_app (flat a) (flat c) (flat b) (flat d)
      (by rw [len_flat k a h1, len_flat k c h3])).symm
where
  addL_app : ∀ (A C B D : List Nat), lenN A = lenN C → addL (A ++ B) (C ++ D) = addL A C ++ addL B D
    | [], [], _, _, _ => rfl
    | [], _ :: C, _, _, h => Nat.noConfusion h
    | _ :: A, [], _, _, h => Nat.noConfusion h
    | x :: A, y :: C, B, D, h => by
      show (x + y) :: addL (A ++ B) (C ++ D) = (x + y) :: (addL A C ++ addL B D)
      rw [addL_app A C B D (Nat.succ.inj h)]

/-- **One layer of the pass on lists: A ++ (A + B).** -/
theorem flat_zeta_node (k : Nat) (a b : BT) (h1 : Full k a) (h2 : Full k b) :
    flat (zeta (.node a b)) = flat (zeta a) ++ addL (flat (zeta a)) (flat (zeta b)) := by
  show flat (zeta a) ++ flat (addT (zeta a) (zeta b)) = _
  rw [flat_add k _ _ (full_zeta k a h1) (full_zeta k b h2)]

/-- **The flattened pass holds at index idx k p the sum below p.** -/
theorem zeta_flat (k : Nat) (t : BT) (ht : Full k t) (p : List Bool) (hp : lenB p = k) :
    nthD (flat (zeta t)) (idx k p) = sub t p := by
  rw [get_flat k (zeta t) (full_zeta k t ht) p hp, zeta_get k t ht p]

end LibAccZetaFlat

#print axioms LibAccZetaFlat.lenN_app
#print axioms LibAccZetaFlat.pow_two_succ
#print axioms LibAccZetaFlat.nth_app_l
#print axioms LibAccZetaFlat.nth_app_r
#print axioms LibAccZetaFlat.idx_lt
#print axioms LibAccZetaFlat.get_flat
#print axioms LibAccZetaFlat.flat_add
#print axioms LibAccZetaFlat.flat_add.addL_app
#print axioms LibAccZetaFlat.flat_zeta_node
#print axioms LibAccZetaFlat.zeta_flat

#print axioms LibAccZetaFlat.len_flat
