/-
  T330 piece 2991. found/Pnp2991 -- cell 3, step C3-7 (s3, TL5f): the zeta pass of window 4 bottom-up on leaf lists.
  stage merges neighbouring blocks A, B into A ++ zipS A B; iter j repeats it j times. Starting from the leaf list cut
  into one-element blocks, j stages give the leaf lists of the zeta transforms of the subtrees at height j (zeta_iter);
  after k stages on a full tree of depth k there is one block, the leaf list of zeta t (lv_zeta). This is the form a
  natrec over k computes.
    * stage, cut, pairs, AllF, iter, sing, mapZ, mapS, pairs_app, mapZ_app, mapS_app, cut_succ, allF_cut, stage_pairs,
      cut_leaves, succ_add', zeta_iter, lv_zeta.
  CIC dependence: none.
-/
import found.Pnp2990
namespace Found.Pnp2991
set_option autoImplicit false
open Found.Pnp2989
open Found.Pnp2990
open LibAccZetaTree (BT Full zeta)

/-- merge neighbouring blocks. -/
def stage : List (List Nat) -> List (List Nat)
  | [] => []
  | [A] => [A]
  | A :: B :: rest => (A ++ zipS A B) :: stage rest

/-- the subtrees at depth m. -/
def cut : Nat -> BT -> List BT
  | 0, t => [t]
  | _ + 1, .leaf v => [.leaf v]
  | m + 1, .node a b => cut m a ++ cut m b

/-- the children of every tree in the list. -/
def pairs : List BT -> List BT
  | [] => []
  | .leaf v :: ts => .leaf v :: pairs ts
  | .node a b :: ts => a :: b :: pairs ts

def AllF (j : Nat) : List BT -> Prop
  | [] => True
  | t :: ts => Full j t ∧ AllF j ts

def iter (j : Nat) (x : List (List Nat)) : List (List Nat) :=
  match j with
  | 0 => x
  | j + 1 => stage (iter j x)

def sing (v : Nat) : List Nat := [v]

def mapZ : List BT -> List (List Nat)
  | [] => []
  | t :: ts => lv (zeta t) :: mapZ ts

def mapS : List Nat -> List (List Nat)
  | [] => []
  | v :: vs => [v] :: mapS vs

theorem pairs_app : forall x y : List BT, pairs (x ++ y) = pairs x ++ pairs y
  | [], _ => rfl
  | .leaf v :: x, y => by
    show .leaf v :: pairs (x ++ y) = .leaf v :: (pairs x ++ pairs y)
    rw [pairs_app x y]
  | .node a b :: x, y => by
    show a :: b :: pairs (x ++ y) = a :: b :: (pairs x ++ pairs y)
    rw [pairs_app x y]

theorem mapZ_app : forall x y : List BT, mapZ (x ++ y) = mapZ x ++ mapZ y
  | [], _ => rfl
  | t :: x, y => by
    show lv (zeta t) :: mapZ (x ++ y) = lv (zeta t) :: (mapZ x ++ mapZ y)
    rw [mapZ_app x y]

theorem mapS_app : forall x y : List Nat, mapS (x ++ y) = mapS x ++ mapS y
  | [], _ => rfl
  | v :: x, y => by
    show [v] :: mapS (x ++ y) = [v] :: (mapS x ++ mapS y)
    rw [mapS_app x y]

theorem cut_succ (j : Nat) : forall (m : Nat) (t : BT), Full ((j + 1) + m) t -> cut (m + 1) t = pairs (cut m t)
  | 0, .leaf _, h => nomatch h
  | 0, .node _ _, _ => rfl
  | _ + 1, .leaf _, h => nomatch h
  | m + 1, .node a b, h => by
    show cut (m + 1) a ++ cut (m + 1) b = pairs (cut m a ++ cut m b)
    rw [pairs_app, cut_succ j m a h.1, cut_succ j m b h.2]

theorem allF_app (j : Nat) : forall x y : List BT, AllF j x -> AllF j y -> AllF j (x ++ y)
  | [], _, _, hy => hy
  | _ :: x, y, hx, hy => ⟨hx.1, allF_app j x y hx.2 hy⟩

theorem allF_cut (J : Nat) : forall (m : Nat) (t : BT), Full (J + m) t -> AllF J (cut m t)
  | 0, _, h => ⟨h, trivial⟩
  | _ + 1, .leaf _, h => nomatch h
  | m + 1, .node a b, h => allF_app J _ _ (allF_cut J m a h.1) (allF_cut J m b h.2)

theorem stage_pairs (j : Nat) : forall ts : List BT, AllF (j + 1) ts -> stage (mapZ (pairs ts)) = mapZ ts
  | [], _ => rfl
  | .leaf _ :: _, h => nomatch h.1
  | .node a b :: ts, h => by
    show (lv (zeta a) ++ zipS (lv (zeta a)) (lv (zeta b))) :: stage (mapZ (pairs ts)) = lv (zeta (.node a b)) :: mapZ ts
    rw [stage_pairs j ts h.2, lv_zeta_node j a b h.1.1 h.1.2]

theorem cut_leaves : forall (m : Nat) (t : BT), Full m t -> mapZ (cut m t) = mapS (lv t)
  | 0, .leaf _, _ => rfl
  | 0, .node _ _, h => nomatch h
  | _ + 1, .leaf _, h => nomatch h
  | m + 1, .node a b, h => by
    show mapZ (cut m a ++ cut m b) = mapS (lv a ++ lv b)
    rw [mapZ_app, mapS_app, cut_leaves m a h.1, cut_leaves m b h.2]

theorem succ_add' (m : Nat) : forall j : Nat, (m + 1) + j = m + (j + 1)
  | 0 => rfl
  | j + 1 => by
    show Nat.succ ((m + 1) + j) = Nat.succ (m + (j + 1))
    rw [succ_add' m j]

/-- **j stages give the zeta leaf lists of the subtrees at height j.** -/
theorem zeta_iter : forall (j m : Nat) (t : BT), Full (m + j) t -> iter j (mapS (lv t)) = mapZ (cut m t)
  | 0, m, t, h => (cut_leaves m t h).symm
  | j + 1, m, t, h => by
    have h1 : Full ((m + 1) + j) t := by rw [succ_add']; exact h
    have h2 : Full ((j + 1) + m) t := by rw [Nat.add_comm]; exact h
    show stage (iter j (mapS (lv t))) = _
    rw [zeta_iter j (m + 1) t h1, cut_succ j m t h2]
    exact stage_pairs j _ (allF_cut (j + 1) m t h2)

/-- **the zeta pass on the leaf list.** -/
theorem lv_zeta (k : Nat) (t : BT) (h : Full k t) : iter k (mapS (lv t)) = [lv (zeta t)] := by
  have h0 : Full (0 + k) t := by rw [Nat.zero_add]; exact h
  exact zeta_iter k 0 t h0

end Found.Pnp2991

#print axioms Found.Pnp2991.pairs_app
#print axioms Found.Pnp2991.mapZ_app
#print axioms Found.Pnp2991.mapS_app
#print axioms Found.Pnp2991.cut_succ
#print axioms Found.Pnp2991.allF_app
#print axioms Found.Pnp2991.allF_cut
#print axioms Found.Pnp2991.stage_pairs
#print axioms Found.Pnp2991.cut_leaves
#print axioms Found.Pnp2991.succ_add'
#print axioms Found.Pnp2991.zeta_iter
#print axioms Found.Pnp2991.lv_zeta
