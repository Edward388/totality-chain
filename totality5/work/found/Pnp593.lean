/-
  T330 piece 593. found/Pnp593 -- the number of leaf calls of the counting algorithm on the
  IMP-style tree is the number of leaves of the tree (route W, algorithmic side: linking the work of
  Pnp592.cntQ to the leaf count of Pnp588/589).

  nleaves T counts the leaves of T; it is the number of root-to-leaf paths (len_fullP). Summing the
  leaf counts of f over the leaves of T reached below rho gives the leaf count of the grafted tree
  (tSum_graft); so procN counts the leaves of procQ (procN_leaves), and with every leaf call 1 the
  sum sumQT counts the leaves of the IMP-style tree (sumQT_one):
      sumQT (fun _ _ => 1) k fuel Ds acc rho = |fullP (seqQ (fun _ => leaf false) k fuel Ds rho)|.
    * nleaves, len_fullP, tSum_congr, tSum_graft, procN_congr, procN_leaves, sumQT_one.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp592

namespace Found.Pnp593

open Found.Pnp327 (upd)
open Found.Pnp337 (DNF)
open Found.Pnp339 (DT ct)
open Found.Pnp364 (fsts)
open Found.Pnp368 (len_app len_map)
open Found.Pnp422 (ht)
open Found.Pnp423 (graft)
open Found.Pnp446 (fullP)
open Found.Pnp557 (tSum stepN)
open Found.Pnp571 (lpath)
open Found.Pnp572 (full procQ seqQ)
open Found.Pnp591 (procN sumQT)

def nleaves : DT -> Nat
  | .leaf _ => 1
  | .node _ l r => nleaves l + nleaves r

theorem len_fullP : forall T : DT, (fullP T).length = nleaves T
  | .leaf _ => rfl
  | .node v l r => by
    show ((fullP l).map (List.cons (v, false)) ++ (fullP r).map (List.cons (v, true))).length = nleaves l + nleaves r
    rw [len_app, len_map, len_map, len_fullP l, len_fullP r]

theorem tSum_congr (g g' : (Nat -> Option Bool) -> Nat) (h : forall r, g r = g' r) :
    forall (T : DT) (rho : Nat -> Option Bool), tSum g T rho = tSum g' T rho
  | .leaf _, rho => h rho
  | .node v l t, rho => by
    show (match rho v with
      | some true => tSum g t rho
      | some false => tSum g l rho
      | none => tSum g l (upd rho v false) + tSum g t (upd rho v true)) =
      (match rho v with
      | some true => tSum g' t rho
      | some false => tSum g' l rho
      | none => tSum g' l (upd rho v false) + tSum g' t (upd rho v true))
    cases rho v with
    | some b =>
      cases b with
      | true => exact tSum_congr g g' h t rho
      | false => exact tSum_congr g g' h l rho
    | none =>
      show tSum g l (upd rho v false) + tSum g t (upd rho v true) =
        tSum g' l (upd rho v false) + tSum g' t (upd rho v true)
      rw [tSum_congr g g' h l (upd rho v false), tSum_congr g g' h t (upd rho v true)]

theorem tSum_graft (f : (Nat -> Option Bool) -> DT) :
    forall (T : DT) (rho : Nat -> Option Bool), tSum (fun r => nleaves (f r)) T rho = nleaves (graft f T rho)
  | .leaf _, _ => rfl
  | .node v l t, rho => by
    show (match rho v with
      | some true => tSum (fun r => nleaves (f r)) t rho
      | some false => tSum (fun r => nleaves (f r)) l rho
      | none => tSum (fun r => nleaves (f r)) l (upd rho v false) + tSum (fun r => nleaves (f r)) t (upd rho v true)) =
      nleaves (match rho v with
      | some true => graft f t rho
      | some false => graft f l rho
      | none => .node v (graft f l (upd rho v false)) (graft f t (upd rho v true)))
    cases rho v with
    | some b =>
      cases b with
      | true => exact tSum_graft f t rho
      | false => exact tSum_graft f l rho
    | none =>
      show tSum (fun r => nleaves (f r)) l (upd rho v false) + tSum (fun r => nleaves (f r)) t (upd rho v true) =
        nleaves (graft f l (upd rho v false)) + nleaves (graft f t (upd rho v true))
      rw [tSum_graft f l (upd rho v false), tSum_graft f t (upd rho v true)]

theorem procN_congr (k : Nat) (D : DNF) (c c' : (Nat -> Option Bool) -> Nat) (h : forall r, c r = c' r) :
    forall (f : Nat) (rho : Nat -> Option Bool), procN k D c f rho = procN k D c' f rho
  | 0, rho => h rho
  | f + 1, rho => by
    show stepN (Nat.ble (ht (ct D rho)) k) (c rho) (tSum (fun r => procN k D c f r) (full (fsts (lpath (ct D rho)))) rho) =
      stepN (Nat.ble (ht (ct D rho)) k) (c' rho) (tSum (fun r => procN k D c' f r) (full (fsts (lpath (ct D rho)))) rho)
    rw [h rho, tSum_congr _ _ (fun r => procN_congr k D c c' h f r)]

theorem procN_leaves (k : Nat) (D : DNF) (cont : (Nat -> Option Bool) -> DT) :
    forall (f : Nat) (rho : Nat -> Option Bool),
      procN k D (fun r => nleaves (cont r)) f rho = nleaves (procQ k D cont f rho)
  | 0, _ => rfl
  | f + 1, rho => by
    show stepN (Nat.ble (ht (ct D rho)) k) (nleaves (cont rho))
        (tSum (fun r => procN k D (fun r => nleaves (cont r)) f r) (full (fsts (lpath (ct D rho)))) rho) =
      nleaves (Found.Pnp551.stepK (Nat.ble (ht (ct D rho)) k) (cont rho)
        (graft (fun r => procQ k D cont f r) (full (fsts (lpath (ct D rho)))) rho))
    rw [tSum_congr _ (fun r => nleaves (procQ k D cont f r)) (fun r => procN_leaves k D cont f r),
      tSum_graft (fun r => procQ k D cont f r)]
    cases Nat.ble (ht (ct D rho)) k with
    | true => rfl
    | false => rfl

/-- With every leaf call 1, the sum over the IMP-style tree is its number of leaves. -/
theorem sumQT_one (k fuel : Nat) : forall (Ds : List DNF) (acc : List DT) (rho : Nat -> Option Bool),
    sumQT (fun _ _ => 1) k fuel Ds acc rho = (fullP (seqQ (fun _ => .leaf false) k fuel Ds rho)).length
  | [], _, _ => rfl
  | D :: Ds, acc, rho => by
    rw [len_fullP]
    show procN k D (fun r => sumQT (fun _ _ => 1) k fuel Ds (acc ++ [ct D r]) r) fuel rho =
      nleaves (procQ k D (fun r => seqQ (fun _ => .leaf false) k fuel Ds r) fuel rho)
    rw [← procN_leaves k D (fun r => seqQ (fun _ => .leaf false) k fuel Ds r) fuel rho]
    refine procN_congr k D _ _ (fun r => ?_) fuel rho
    rw [sumQT_one k fuel Ds (acc ++ [ct D r]) r, len_fullP]

end Found.Pnp593

#print axioms Found.Pnp593.len_fullP
#print axioms Found.Pnp593.tSum_congr
#print axioms Found.Pnp593.tSum_graft
#print axioms Found.Pnp593.procN_congr
#print axioms Found.Pnp593.procN_leaves
#print axioms Found.Pnp593.sumQT_one
