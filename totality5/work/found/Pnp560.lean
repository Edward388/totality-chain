/-
  T330 piece 560. found/Pnp560 -- comparing sums over the leaves of the adaptive tree (route W,
  algorithmic side: the work of the counting algorithm of Pnp559 is a sum of the same shape).

  If g is at most B times h at every leaf, the sums over the leaves of a tree (Pnp557.tSum) and of
  the adaptive tree (Pnp557.sumKT) keep that bound (tSum_mono, sumKT_mono). A tree of height h has
  at most 2^h leaves (tSum_one), and when every DNF is short the adaptive tree has the single leaf
  rho (sumKT_skip).
    * md, tSum_mono, sumKT_mono, tSum_one, sumKT_skip.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp559
import lib.Semi

namespace Found.Pnp560

open Found.Pnp327 (upd)
open Found.Pnp329 (ext)
open Found.Pnp337 (DNF evalDNF)
open Found.Pnp339 (DT ct)
open Found.Pnp422 (ht mx le_mx_l le_mx_r pow2_mono)
open Found.Pnp553 (one_mul' dbl_mul le_pow_node)
open Found.Pnp557 (tSum stepN sumKT)

theorem md (B x y : Nat) : B * x + B * y = B * (x + y) := by lib_nat

/-- Leafwise bounds pass to the sum over the leaves of a tree. -/
theorem tSum_mono (g h : (Nat -> Option Bool) -> Nat) (B : Nat) (H : forall s, g s <= B * h s) :
    forall (T : DT) (rho : Nat -> Option Bool), tSum g T rho <= B * tSum h T rho
  | .leaf _, rho => H rho
  | .node v l t, rho => by
    cases e : rho v with
    | some b =>
      cases b with
      | true =>
        have g1 : forall q : (Nat -> Option Bool) -> Nat, tSum q (.node v l t) rho = tSum q t rho := fun q => by
          show (match rho v with
            | some true => tSum q t rho
            | some false => tSum q l rho
            | none => tSum q l (upd rho v false) + tSum q t (upd rho v true)) = _
          rw [e]
        rw [g1 g, g1 h]
        exact tSum_mono g h B H t rho
      | false =>
        have g1 : forall q : (Nat -> Option Bool) -> Nat, tSum q (.node v l t) rho = tSum q l rho := fun q => by
          show (match rho v with
            | some true => tSum q t rho
            | some false => tSum q l rho
            | none => tSum q l (upd rho v false) + tSum q t (upd rho v true)) = _
          rw [e]
        rw [g1 g, g1 h]
        exact tSum_mono g h B H l rho
    | none =>
      have g1 : forall q : (Nat -> Option Bool) -> Nat,
          tSum q (.node v l t) rho = tSum q l (upd rho v false) + tSum q t (upd rho v true) := fun q => by
        show (match rho v with
          | some true => tSum q t rho
          | some false => tSum q l rho
          | none => tSum q l (upd rho v false) + tSum q t (upd rho v true)) = _
        rw [e]
      rw [g1 g, g1 h, (md B _ _).symm]
      exact Nat.add_le_add (tSum_mono g h B H l _) (tSum_mono g h B H t _)

/-- Leafwise bounds pass to the sum over the leaves of the adaptive tree. -/
theorem sumKT_mono (g h : List DT -> (Nat -> Option Bool) -> Nat) (B : Nat) (H : forall Ts s, g Ts s <= B * h Ts s)
    (k : Nat) : forall (Ds : List DNF) (acc : List DT) (rho : Nat -> Option Bool),
      sumKT g k Ds acc rho <= B * sumKT h k Ds acc rho
  | [], acc, rho => H acc rho
  | D :: Ds, acc, rho => by
    show stepN (Nat.ble (ht (ct D rho)) k) (sumKT g k Ds (acc ++ [ct D rho]) rho)
        (tSum (fun s => sumKT g k Ds (acc ++ [.leaf (evalDNF (ext s) D)]) s) (ct D rho) rho)
      <= B * stepN (Nat.ble (ht (ct D rho)) k) (sumKT h k Ds (acc ++ [ct D rho]) rho)
        (tSum (fun s => sumKT h k Ds (acc ++ [.leaf (evalDNF (ext s) D)]) s) (ct D rho) rho)
    cases Nat.ble (ht (ct D rho)) k with
    | true => exact sumKT_mono g h B H k Ds _ rho
    | false => exact tSum_mono _ _ B (fun s => sumKT_mono g h B H k Ds _ s) (ct D rho) rho

/-- A tree of height h has at most 2^h leaves below any restriction. -/
theorem tSum_one : forall (T : DT) (rho : Nat -> Option Bool), tSum (fun _ => 1) T rho <= 2 ^ (ht T)
  | .leaf _, _ => Nat.le_refl 1
  | .node v l t, rho => by
    cases e : rho v with
    | some b =>
      cases b with
      | true =>
        have g1 : tSum (fun _ => 1) (.node v l t) rho = tSum (fun _ => 1) t rho := by
          show (match rho v with
            | some true => tSum (fun _ => 1) t rho
            | some false => tSum (fun _ => 1) l rho
            | none => tSum (fun _ => 1) l (upd rho v false) + tSum (fun _ => 1) t (upd rho v true)) = _
          rw [e]
        rw [g1]
        exact Nat.le_trans (tSum_one t rho) (pow2_mono _ _ (Nat.le_trans (le_mx_r (ht l) (ht t)) (Nat.le_succ _)))
      | false =>
        have g1 : tSum (fun _ => 1) (.node v l t) rho = tSum (fun _ => 1) l rho := by
          show (match rho v with
            | some true => tSum (fun _ => 1) t rho
            | some false => tSum (fun _ => 1) l rho
            | none => tSum (fun _ => 1) l (upd rho v false) + tSum (fun _ => 1) t (upd rho v true)) = _
          rw [e]
        rw [g1]
        exact Nat.le_trans (tSum_one l rho) (pow2_mono _ _ (Nat.le_trans (le_mx_l (ht l) (ht t)) (Nat.le_succ _)))
    | none =>
      have g1 : tSum (fun _ => 1) (.node v l t) rho =
          tSum (fun _ => 1) l (upd rho v false) + tSum (fun _ => 1) t (upd rho v true) := by
        show (match rho v with
          | some true => tSum (fun _ => 1) t rho
          | some false => tSum (fun _ => 1) l rho
          | none => tSum (fun _ => 1) l (upd rho v false) + tSum (fun _ => 1) t (upd rho v true)) = _
        rw [e]
      rw [g1]
      show _ <= 2 ^ (mx (ht l) (ht t)) * 2
      rw [Found.Pnp335.dbl]
      exact Nat.add_le_add (Nat.le_trans (tSum_one l _) (pow2_mono _ _ (le_mx_l _ _)))
        (Nat.le_trans (tSum_one t _) (pow2_mono _ _ (le_mx_r _ _)))

/-- With every DNF short, the adaptive tree has the single leaf rho. -/
theorem sumKT_skip (g : List DT -> (Nat -> Option Bool) -> Nat) (k : Nat) (rho : Nat -> Option Bool) :
    forall (Ds : List DNF) (acc : List DT), (forall D, D ∈ Ds -> Nat.ble (ht (ct D rho)) k = true) ->
      sumKT g k Ds acc rho = g (acc ++ Ds.map (fun D => ct D rho)) rho
  | [], acc, _ => by
    show g acc rho = g (acc ++ []) rho
    rw [Found.Pnp555.app_nil']
  | D :: Ds, acc, H => by
    show stepN (Nat.ble (ht (ct D rho)) k) (sumKT g k Ds (acc ++ [ct D rho]) rho)
      (tSum (fun s => sumKT g k Ds (acc ++ [.leaf (evalDNF (ext s) D)]) s) (ct D rho) rho) = _
    rw [H D (List.Mem.head _), sumKT_skip g k rho Ds (acc ++ [ct D rho]) (fun D' hD' => H D' (List.Mem.tail _ hD')),
      Found.Pnp456.app_assoc']
    try rfl

end Found.Pnp560

#print axioms Found.Pnp560.md
#print axioms Found.Pnp560.tSum_mono
#print axioms Found.Pnp560.sumKT_mono
#print axioms Found.Pnp560.tSum_one
#print axioms Found.Pnp560.sumKT_skip
