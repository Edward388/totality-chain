/-
  T330 piece 2875. found/Pnp2875 -- cell 3, step C2b-3d: the zeta pass as k block passes over the table.
  The register machine cannot recurse on the tree; it runs passes over the table. With the table cut into blocks,
  one pass replaces each adjacent pair of blocks A, B by A and zipAdd A B (passB) and then glues each pair into one
  block (grp). Starting from the singleton blocks of a full tree of depth k (subsD k t, the subtrees at depth k),
  k rounds of grp after passB give the single block flat (zeta t) (zeta_passes). The step is: on the subtrees at depth
  d + 1, one round gives the subtrees at depth d (round_step), by Pnp2874.flat_zeta_node on each pair.
    * fz, passB, grp, pairN, subsD, round, rounds, full_subs, len_subs, pair_app, pair_subs, round_pairs, round_step,
      subs_leaf, zeta_passes.
  CIC dependence: none.
-/
import found.Pnp2874
namespace Found.Pnp2875
set_option autoImplicit false
open LibAccZetaTree (BT Full zeta)
open Found.Pnp2874 (flat zipAdd flat_zeta_node len_app)

def fz (t : BT) : List Nat := flat (zeta t)

def passB : List (List Nat) -> List (List Nat)
  | [] => []
  | [a] => [a]
  | a :: b :: rest => a :: zipAdd a b :: passB rest

def grp : List (List Nat) -> List (List Nat)
  | [] => []
  | [a] => [a]
  | a :: b :: rest => (a ++ b) :: grp rest

/-- Pair adjacent trees into nodes. -/
def pairN : List BT -> List BT
  | [] => []
  | [a] => [a]
  | a :: b :: rest => BT.node a b :: pairN rest

/-- The subtrees at depth d, left to right. -/
def subsD : Nat -> BT -> List BT
  | 0, t => [t]
  | _ + 1, .leaf v => [.leaf v]
  | d + 1, .node a b => subsD d a ++ subsD d b

def round (L : List (List Nat)) : List (List Nat) := grp (passB L)

def rounds : Nat -> List (List Nat) -> List (List Nat)
  | 0, L => L
  | n + 1, L => rounds n (round L)

def mapL (f : BT -> List Nat) : List BT -> List (List Nat)
  | [] => []
  | t :: ts => f t :: mapL f ts

def AllFull (j : Nat) : List BT -> Prop
  | [] => True
  | t :: ts => Full j t /\ AllFull j ts

theorem allF_app (j : Nat) : forall (a b : List BT), AllFull j a -> AllFull j b -> AllFull j (a ++ b)
  | [], _, _, hb => hb
  | _ :: a, b, ha, hb => And.intro ha.1 (allF_app j a b ha.2 hb)

theorem full_subs : forall (d j : Nat) (t : BT), Full (d + j) t -> AllFull j (subsD d t)
  | 0, j, t, h => by
    have e : 0 + j = j := Nat.zero_add j
    rw [e] at h
    exact And.intro h True.intro
  | d + 1, j, .leaf _, h => by
    have e : d + 1 + j = (d + j) + 1 := Nat.add_right_comm d 1 j
    rw [e] at h
    exact nomatch h
  | d + 1, j, .node a b, h => by
    have e : d + 1 + j = (d + j) + 1 := Nat.add_right_comm d 1 j
    rw [e] at h
    exact allF_app j _ _ (full_subs d j a h.1) (full_subs d j b h.2)

def Even' : Nat -> Prop
  | 0 => True
  | 1 => False
  | n + 2 => Even' n

theorem len_subs : forall (d k : Nat) (t : BT), Full (d + 1 + k) t -> Even' (subsD (d + 1) t).length
  | 0, k, .leaf _, h => by
    have e : 0 + 1 + k = k + 1 := by rw [Nat.zero_add, Nat.add_comm]
    rw [e] at h; exact nomatch h
  | 0, _, .node _ _, _ => True.intro
  | d + 1, k, .leaf _, h => by
    have e : d + 1 + 1 + k = (d + 1 + k) + 1 := Nat.add_right_comm (d + 1) 1 k
    rw [e] at h; exact nomatch h
  | d + 1, k, .node a b, h => by
    have e : d + 1 + 1 + k = (d + 1 + k) + 1 := Nat.add_right_comm (d + 1) 1 k
    rw [e] at h
    show Even' (subsD (d + 1) a ++ subsD (d + 1) b).length
    exact even_app _ _ (len_subs d k a h.1) (len_subs d k b h.2)
where
  even_add : forall (m n : Nat), Even' m -> Even' n -> Even' (m + n)
    | 0, n, _, hn => by rw [Nat.zero_add]; exact hn
    | 1, _, hm, _ => nomatch hm
    | m + 2, n, hm, hn => by
      have e : m + 2 + n = (m + n) + 2 := Nat.add_right_comm m 2 n
      rw [e]; exact even_add m n hm hn
  lenB : forall (a b : List BT), (a ++ b).length = a.length + b.length
    | [], b => (Nat.zero_add b.length).symm
    | _ :: a, b => by
      show (a ++ b).length + 1 = (a.length + 1) + b.length
      rw [lenB a b, Nat.add_right_comm]
  even_app : forall (a b : List BT), Even' a.length -> Even' b.length -> Even' (a ++ b).length
    | a, b, ha, hb => by
      rw [lenB a b]; exact even_add _ _ ha hb

theorem pair_app : forall (a b : List BT), Even' a.length -> pairN (a ++ b) = pairN a ++ pairN b
  | [], _, _ => rfl
  | [_], _, h => nomatch h
  | x :: y :: a, b, h => congrArg (List.cons (BT.node x y)) (pair_app a b h)

theorem pair_subs : forall (d k : Nat) (t : BT), Full (d + 1 + k) t -> pairN (subsD (d + 1) t) = subsD d t
  | 0, k, .leaf _, h => by
    have e : 0 + 1 + k = k + 1 := by rw [Nat.zero_add, Nat.add_comm]
    rw [e] at h; exact nomatch h
  | 0, _, .node _ _, _ => rfl
  | d + 1, k, .leaf _, h => by
    have e : d + 1 + 1 + k = (d + 1 + k) + 1 := Nat.add_right_comm (d + 1) 1 k
    rw [e] at h; exact nomatch h
  | d + 1, k, .node a b, h => by
    have e : d + 1 + 1 + k = (d + 1 + k) + 1 := Nat.add_right_comm (d + 1) 1 k
    rw [e] at h
    show pairN (subsD (d + 1) a ++ subsD (d + 1) b) = subsD d a ++ subsD d b
    rw [pair_app _ _ (len_subs d k a h.1), pair_subs d k a h.1, pair_subs d k b h.2]

/-- One round on a list of full trees of the same depth is the round on the paired trees. -/
theorem round_pairs (j : Nat) : forall ts : List BT, AllFull j ts -> round (mapL fz ts) = mapL fz (pairN ts)
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: ts, h => by
    show (fz a ++ zipAdd (fz a) (fz b)) :: round (mapL fz ts) = fz (BT.node a b) :: mapL fz (pairN ts)
    rw [round_pairs j ts h.2.2]
    show _ = flat (zeta (BT.node a b)) :: _
    rw [flat_zeta_node j a b h.1 h.2.1]
    rfl

theorem round_step (d k : Nat) (t : BT) (h : Full (d + 1 + k) t) :
    round (mapL fz (subsD (d + 1) t)) = mapL fz (subsD d t) := by
  rw [round_pairs k _ (full_subs (d + 1) k t h), pair_subs d k t h]

theorem rounds_gen : forall (d k : Nat) (t : BT), Full (d + k) t -> rounds d (mapL fz (subsD d t)) = [fz t]
  | 0, _, _, _ => rfl
  | d + 1, k, t, h => by
    show rounds d (round (mapL fz (subsD (d + 1) t))) = [fz t]
    have h' : Full (d + 1 + k) t := h
    rw [round_step d k t h']
    have e : d + 1 + k = d + (k + 1) := by rw [Nat.add_assoc, Nat.add_comm 1 k]
    rw [e] at h'
    exact rounds_gen d (k + 1) t h'

/-- **k rounds from the singleton blocks give flat (zeta t).** -/
theorem zeta_passes (d : Nat) (t : BT) (h : Full d t) : rounds d (mapL fz (subsD d t)) = [fz t] :=
  rounds_gen d 0 t h

end Found.Pnp2875

#print axioms Found.Pnp2875.allF_app
#print axioms Found.Pnp2875.full_subs
#print axioms Found.Pnp2875.len_subs
#print axioms Found.Pnp2875.pair_app
#print axioms Found.Pnp2875.pair_subs
#print axioms Found.Pnp2875.round_pairs
#print axioms Found.Pnp2875.round_step
#print axioms Found.Pnp2875.rounds_gen
#print axioms Found.Pnp2875.zeta_passes
