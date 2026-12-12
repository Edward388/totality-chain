/-
  T330 piece 518. found/Pnp518 -- the leaves of the base tree are the leaves of the grafted trees
  at the restrictions of the fixed places (route W, algorithmic side: Impagliazzo, Matthews and
  Paturi 2012, Section 3; the work of the base is summed over the restrictions of the last level).

  leafSum f ps rho adds lv (f sigma) over the assignments sigma of the free variables among ps on
  top of rho. Grafting f on the full tree of ps has exactly that many leaves (lv_graft_full), so
  the work of the base (Pnp516.baseT) is the sum of the sizes of the sequence trees at the
  restrictions of the fixed places (Pnp424.nodes_lv).
    * leafSum, lv_graft_full.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp516
import found.Pnp424

namespace Found.Pnp518

open Found.Pnp327 (upd)
open Found.Pnp339 (DT)
open Found.Pnp423 (graft)
open Found.Pnp424 (lv)
open Found.Pnp516 (fullT)

/-- The leaves of f over the assignments of the free variables among ps. -/
def leafSum (f : (Nat -> Option Bool) -> DT) : List Nat -> (Nat -> Option Bool) -> Nat
  | [], rho => lv (f rho)
  | v :: ps, rho => match rho v with
    | some true => leafSum f ps rho
    | some false => leafSum f ps rho
    | none => leafSum f ps (upd rho v false) + leafSum f ps (upd rho v true)

theorem lv_graft_full (f : (Nat -> Option Bool) -> DT) :
    forall (ps : List Nat) (rho : Nat -> Option Bool), lv (graft f (fullT ps) rho) = leafSum f ps rho
  | [], _ => rfl
  | v :: ps, rho => by
    have hl := lv_graft_full f ps
    cases e : rho v with
    | some b =>
      cases b with
      | true =>
        have g : graft f (fullT (v :: ps)) rho = graft f (fullT ps) rho := by
          show (match rho v with
            | some true => graft f (fullT ps) rho
            | some false => graft f (fullT ps) rho
            | none => DT.node v (graft f (fullT ps) (upd rho v false)) (graft f (fullT ps) (upd rho v true))) = _
          rw [e]
        have h : leafSum f (v :: ps) rho = leafSum f ps rho := by
          show (match rho v with
            | some true => leafSum f ps rho
            | some false => leafSum f ps rho
            | none => leafSum f ps (upd rho v false) + leafSum f ps (upd rho v true)) = _
          rw [e]
        rw [g, h]
        exact hl rho
      | false =>
        have g : graft f (fullT (v :: ps)) rho = graft f (fullT ps) rho := by
          show (match rho v with
            | some true => graft f (fullT ps) rho
            | some false => graft f (fullT ps) rho
            | none => DT.node v (graft f (fullT ps) (upd rho v false)) (graft f (fullT ps) (upd rho v true))) = _
          rw [e]
        have h : leafSum f (v :: ps) rho = leafSum f ps rho := by
          show (match rho v with
            | some true => leafSum f ps rho
            | some false => leafSum f ps rho
            | none => leafSum f ps (upd rho v false) + leafSum f ps (upd rho v true)) = _
          rw [e]
        rw [g, h]
        exact hl rho
    | none =>
      have g : graft f (fullT (v :: ps)) rho =
          .node v (graft f (fullT ps) (upd rho v false)) (graft f (fullT ps) (upd rho v true)) := by
        show (match rho v with
          | some true => graft f (fullT ps) rho
          | some false => graft f (fullT ps) rho
          | none => DT.node v (graft f (fullT ps) (upd rho v false)) (graft f (fullT ps) (upd rho v true))) = _
        rw [e]
      have h : leafSum f (v :: ps) rho = leafSum f ps (upd rho v false) + leafSum f ps (upd rho v true) := by
        show (match rho v with
          | some true => leafSum f ps rho
          | some false => leafSum f ps rho
          | none => leafSum f ps (upd rho v false) + leafSum f ps (upd rho v true)) = _
        rw [e]
      rw [g, h]
      show lv (graft f (fullT ps) (upd rho v false)) + lv (graft f (fullT ps) (upd rho v true)) = _
      rw [hl, hl]

end Found.Pnp518

#print axioms Found.Pnp518.lv_graft_full
