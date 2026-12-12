/-
  T330 piece 206. found/Pnp206 -- the hypercube is connected.

    * walk_app_l, walk_app_r, walk_sh, walk_trans: moving walks into appended and shifted lists
      and joining them;
    * match_edge: the matching edge (i, i + 2^d) of Q (d+1);
    * conn_q: any two vertices below 2^d are joined by a walk in Q d; q_conn: Conn (Q d) (2^d) t.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp205

namespace Found.Pnp206

open Found.Pnp189 (Edges edgeAt Walk)
open Found.Pnp190 (Conn)
open Found.Pnp200 (edge_app_l edge_app_r edge_lt)
open Found.Pnp204 (p2 shE mt Q)
open Found.Pnp205 (edge_sh_of edge_mt split_ge)

def mapAdd (k : Nat) : List Nat -> List Nat
  | [] => []
  | j :: js => (k + j) :: mapAdd k js

theorem walk_app_l (A B : Edges) (u : Nat) (js : List Nat) (t : Nat) (w : Walk A u js t) : Walk (A ++ B) u js t := by
  induction w with
  | nil v => exact Walk.nil v
  | cons v v' t j js he _ ih =>
    refine Walk.cons v v' t j js ?_ ih
    cases he with
    | inl h => exact Or.inl (by rw [edge_app_l B A j (edge_lt A j _ h)]; exact h)
    | inr h => exact Or.inr (by rw [edge_app_l B A j (edge_lt A j _ h)]; exact h)

theorem walk_app_r (A B : Edges) (u : Nat) (js : List Nat) (t : Nat) (w : Walk B u js t) :
    Walk (A ++ B) u (mapAdd A.length js) t := by
  induction w with
  | nil v => exact Walk.nil v
  | cons v v' t j js he _ ih =>
    refine Walk.cons v v' t (A.length + j) (mapAdd A.length js) ?_ ih
    rw [edge_app_r B A j]
    exact he

theorem walk_sh (c : Nat) (E : Edges) (u : Nat) (js : List Nat) (t : Nat) (w : Walk E u js t) :
    Walk (shE c E) (u + c) js (t + c) := by
  induction w with
  | nil v => exact Walk.nil (v + c)
  | cons v v' t j js he _ ih =>
    refine Walk.cons (v + c) (v' + c) (t + c) j js ?_ ih
    cases he with
    | inl h => exact Or.inl (edge_sh_of c E j v v' h)
    | inr h => exact Or.inr (edge_sh_of c E j v' v h)

theorem walk_trans (E : Edges) (u : Nat) (js : List Nat) (v : Nat) (w : Walk E u js v) :
    forall (ks : List Nat) (t : Nat), Walk E v ks t -> Walk E u (js ++ ks) t := by
  induction w with
  | nil _ => intro ks t w2; exact w2
  | cons a a' b j js he _ ih =>
    intro ks t w2
    exact Walk.cons a a' t j (js ++ ks) he (ih ks t w2)

theorem match_edge (d i : Nat) (hi : i < p2 d) :
    edgeAt (Q (d + 1)) ((Q d).length + ((shE (p2 d) (Q d)).length + i)) = some (i, i + p2 d) := by
  show edgeAt (Q d ++ (shE (p2 d) (Q d) ++ mt (p2 d) (p2 d))) _ = _
  rw [edge_app_r, edge_app_r]
  exact edge_mt (p2 d) (p2 d) i hi

theorem lt_of_add_lt (a b N : Nat) (h : a + N < b + N) : a < b := by
  cases Nat.lt_or_ge a b with
  | inl t => exact t
  | inr t => exact absurd (Nat.lt_of_lt_of_le h (Nat.add_le_add_right t N)) (Nat.lt_irrefl _)

theorem conn_q : forall (d u t : Nat), u < p2 d -> t < p2 d -> Exists fun js => Walk (Q d) u js t
  | 0, u, t, hu, ht => by
    cases u with
    | succ u => exact absurd (Nat.lt_of_succ_lt_succ hu) (Nat.not_lt_zero u)
    | zero =>
      cases t with
      | succ t => exact absurd (Nat.lt_of_succ_lt_succ ht) (Nat.not_lt_zero t)
      | zero => exact Exists.intro [] (Walk.nil 0)
  | d + 1, u, t, hu, ht => by
    let N := p2 d
    have lower : forall a b, a < N -> b < N -> Exists fun js => Walk (Q (d + 1)) a js b := fun a b ha hb => by
      cases conn_q d a b ha hb with
      | intro js w => exact Exists.intro js (walk_app_l _ _ a js b w)
    have upper : forall a b, a < N -> b < N -> Exists fun js => Walk (Q (d + 1)) (a + N) js (b + N) := fun a b ha hb => by
      cases conn_q d a b ha hb with
      | intro js w =>
        have w1 := walk_sh N (Q d) a js b w
        have w2 := walk_app_l (shE N (Q d)) (mt N N) _ js _ w1
        exact Exists.intro _ (walk_app_r (Q d) _ _ _ _ w2)
    have up : forall i, i < N -> Walk (Q (d + 1)) i [(Q d).length + ((shE N (Q d)).length + i)] (i + N) :=
      fun i hi => Walk.cons i (i + N) (i + N) _ [] (Or.inl (match_edge d i hi)) (Walk.nil _)
    have down : forall i, i < N -> Walk (Q (d + 1)) (i + N) [(Q d).length + ((shE N (Q d)).length + i)] i :=
      fun i hi => Walk.cons (i + N) i i _ [] (Or.inr (match_edge d i hi)) (Walk.nil _)
    cases Nat.lt_or_ge u N with
    | inl lu =>
      cases Nat.lt_or_ge t N with
      | inl lt => exact lower u t lu lt
      | inr gt =>
        cases split_ge N t gt with
        | intro t' ht' =>
          have t'lt : t' < N := lt_of_add_lt t' N N (by rw [← ht']; exact ht)
          cases lower u t' lu t'lt with
          | intro js w =>
            rw [ht']
            exact Exists.intro _ (walk_trans _ u js t' w _ _ (up t' t'lt))
    | inr gu =>
      cases split_ge N u gu with
      | intro u' hu' =>
        have u'lt : u' < N := lt_of_add_lt u' N N (by rw [← hu']; exact hu)
        rw [hu']
        cases Nat.lt_or_ge t N with
        | inl lt =>
          cases lower u' t u'lt lt with
          | intro js w => exact Exists.intro _ (walk_trans _ _ _ u' (down u' u'lt) js t w)
        | inr gt =>
          cases split_ge N t gt with
          | intro t' ht' =>
            have t'lt : t' < N := lt_of_add_lt t' N N (by rw [← ht']; exact ht)
            rw [ht']
            exact upper u' t' u'lt t'lt

theorem q_conn (d t : Nat) (ht : t < p2 d) : Conn (Q d) (p2 d) t := fun u hu => conn_q d u t hu ht

end Found.Pnp206

#print axioms Found.Pnp206.walk_app_l
#print axioms Found.Pnp206.walk_app_r
#print axioms Found.Pnp206.walk_sh
#print axioms Found.Pnp206.walk_trans
#print axioms Found.Pnp206.match_edge
#print axioms Found.Pnp206.lt_of_add_lt
#print axioms Found.Pnp206.conn_q
#print axioms Found.Pnp206.q_conn
