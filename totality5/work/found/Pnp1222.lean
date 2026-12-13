/-
  T330 piece 1222. found/Pnp1222 -- cones of a graph with few in-arcs (route (a)-2, step (vii),
  PNP_MAP note 91 progress 24, step S7 of the PPST segregator theorem: for a node map arcs giving
  the in-arcs of each node, cone t Y lists Y and, through the in-arcs, the cones of depth t - 1 of
  its in-neighbours; if every node has at most k in-arcs, the cone of depth t has at most (k+1)^t
  entries (len_cone); cones grow with depth (cone_mono, cone_add) and compose (cone_comp): a node in
  the depth-b cone of a node in the depth-a cone of Y is in the depth-(b + a) cone of Y).

  catMap, cone; mem_catMap, len_catMap, e_cm, e_pk, len_cone, cone_head, catInv, cone_mono, cone_add, cone_comp.
    * catMap, cone; mem_catMap, len_catMap, e_cm, e_pk, len_cone, cone_head, catInv, cone_mono, cone_add, cone_comp.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp714
import found.Pnp1179
import lib.Semi

namespace Found.Pnp1222

open Found.Pnp1179 (pw)
open Found.Pnp714 (mem_l mem_r)

/-- Concatenate f over a list. -/
def catMap (f : Nat -> List Nat) : List Nat -> List Nat
  | [] => []
  | w :: l => f w ++ catMap f l

/-- The cone of depth t of Y along the in-arcs. -/
def cone (arcs : Nat -> List Nat) : Nat -> Nat -> List Nat
  | 0, Y => [Y]
  | t + 1, Y => Y :: catMap (fun X => cone arcs t X) (arcs Y)

theorem mem_catMap (f : Nat -> List Nat) (x : Nat) : forall (l : List Nat) (w : Nat), w ∈ l -> x ∈ f w -> x ∈ catMap f l
  | [], _, h, _ => nomatch h
  | w' :: l, w, h, hx => by
    cases h with
    | head => exact mem_l (f w') (catMap f l) hx
    | tail _ h' => exact mem_r (f w') (catMap f l) (mem_catMap f x l w h' hx)

theorem len_app (A B : List Nat) : (A ++ B).length = A.length + B.length := Found.Pnp714.len_app A B

theorem e_cm (b c : Nat) : (c + 1) * b = b + c * b := by lib_nat

theorem len_catMap (f : Nat -> List Nat) (B : Nat) (hB : forall w, (f w).length <= B) :
    forall l : List Nat, (catMap f l).length <= l.length * B
  | [] => Nat.zero_le _
  | w :: l => by
    show (f w ++ catMap f l).length <= (l.length + 1) * B
    rw [len_app, e_cm]
    exact Nat.add_le_add (hB w) (len_catMap f B hB l)

theorem e_pk (k P : Nat) (hP : 1 <= P) : 1 + k * P <= (k + 1) * P := by
  rw [e_cm]
  exact Nat.add_le_add_right hP _

theorem len_cone (arcs : Nat -> List Nat) (k : Nat) (hk : forall Y, (arcs Y).length <= k) :
    forall t Y, (cone arcs t Y).length <= pw (k + 1) t
  | 0, _ => Nat.le_refl 1
  | t + 1, Y => by
    show (catMap (fun X => cone arcs t X) (arcs Y)).length + 1 <= (k + 1) * pw (k + 1) t
    have h1 := len_catMap (fun X => cone arcs t X) (pw (k + 1) t) (fun X => len_cone arcs k hk t X) (arcs Y)
    have h2 : (arcs Y).length * pw (k + 1) t <= k * pw (k + 1) t := Nat.mul_le_mul_right _ (hk Y)
    have h3 := e_pk k (pw (k + 1) t) (Found.Pnp1179.pw_pos (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) t)
    rw [Nat.add_comm]
    exact Nat.le_trans (Nat.add_le_add_left (Nat.le_trans h1 h2) 1) h3

theorem cone_head (arcs : Nat -> List Nat) : forall t Y, Y ∈ cone arcs t Y
  | 0, _ => List.Mem.head _
  | _ + 1, _ => List.Mem.head _

theorem catInv (f : Nat -> List Nat) (x : Nat) : forall l : List Nat, x ∈ catMap f l ->
    Exists fun w => w ∈ l /\ x ∈ f w
  | [], h => nomatch h
  | w :: l, h => by
    cases Found.Pnp687.mem_app_inv (f w) (catMap f l) h with
    | inl h1 => exact ⟨w, List.Mem.head _, h1⟩
    | inr h2 =>
      obtain ⟨v, hv, hx⟩ := catInv f x l h2
      exact ⟨v, List.Mem.tail _ hv, hx⟩

theorem cone_mono (arcs : Nat -> List Nat) : forall t X Y, X ∈ cone arcs t Y -> X ∈ cone arcs (t + 1) Y
  | 0, X, Y, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h' => exact nomatch h'
  | t + 1, X, Y, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h' =>
      obtain ⟨W, hW, hX⟩ := catInv (fun Z => cone arcs t Z) X (arcs Y) h'
      exact List.Mem.tail _ (mem_catMap (fun Z => cone arcs (t + 1) Z) X (arcs Y) W hW (cone_mono arcs t X W hX))

theorem cone_add (arcs : Nat -> List Nat) (t : Nat) (X Y : Nat) (h : X ∈ cone arcs t Y) :
    forall c, X ∈ cone arcs (t + c) Y
  | 0 => h
  | c + 1 => cone_mono arcs (t + c) X Y (cone_add arcs t X Y h c)

theorem cone_comp (arcs : Nat -> List Nat) (b : Nat) : forall a X Y Z, X ∈ cone arcs a Y -> Z ∈ cone arcs b X ->
    Z ∈ cone arcs (b + a) Y
  | 0, X, Y, Z, h, hZ => by
    cases h with
    | head => exact hZ
    | tail _ h' => exact nomatch h'
  | a + 1, X, Y, Z, h, hZ => by
    cases h with
    | head => exact cone_add arcs b Z X hZ (a + 1)
    | tail _ h' =>
      obtain ⟨W, hW, hX⟩ := catInv (fun V => cone arcs a V) X (arcs Y) h'
      exact List.Mem.tail _ (mem_catMap (fun V => cone arcs (b + a) V) Z (arcs Y) W hW (cone_comp arcs b a X W Z hX hZ))

end Found.Pnp1222
#print axioms Found.Pnp1222.mem_catMap
#print axioms Found.Pnp1222.len_app
#print axioms Found.Pnp1222.e_cm
#print axioms Found.Pnp1222.len_catMap
#print axioms Found.Pnp1222.e_pk
#print axioms Found.Pnp1222.len_cone
#print axioms Found.Pnp1222.cone_head
#print axioms Found.Pnp1222.catInv
#print axioms Found.Pnp1222.cone_mono
#print axioms Found.Pnp1222.cone_add
#print axioms Found.Pnp1222.cone_comp
