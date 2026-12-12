/-
  T330 piece 572. found/Pnp572 -- the IMP-style tree that queries all variables of a long branch
  (route W, algorithmic side: Impagliazzo, Matthews and Paturi 2012, Lemma 3.3).

  full vs is the complete tree that queries the variables vs in order; every root-to-leaf path of it
  answers exactly vs (full_path). procQ k D cont works on one DNF: while the canonical tree of D
  under the current restriction is taller than k, it queries in full the variables of a longest
  branch of that tree (Pnp571.lpath) and looks again (fuel bounds the rounds); then it continues
  with cont. seqQ does this for each DNF of a list in turn. Every round adds to every path more
  than k queries of one DNF, and leaves are partial assignments.
    * full, procQ, seqQ; full_path, seqQ_nil, seqQ_cons, procQ_zero, procQ_succ.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp571

namespace Found.Pnp572

open Found.Pnp337 (DNF)
open Found.Pnp339 (DT ct)
open Found.Pnp341 (Follows)
open Found.Pnp364 (fsts)
open Found.Pnp422 (ht)
open Found.Pnp423 (graft)
open Found.Pnp551 (stepK)
open Found.Pnp571 (lpath)

/-- The complete tree querying vs in order. -/
def full : List Nat -> DT
  | [] => .leaf false
  | v :: vs => .node v (full vs) (full vs)

/-- Work on one DNF for at most fuel rounds, then continue. -/
def procQ (k : Nat) (D : DNF) (cont : (Nat -> Option Bool) -> DT) : Nat -> (Nat -> Option Bool) -> DT
  | 0, rho => cont rho
  | f + 1, rho => stepK (Nat.ble (ht (ct D rho)) k) (cont rho)
      (graft (fun r => procQ k D cont f r) (full (fsts (lpath (ct D rho)))) rho)

/-- The IMP-style tree over a list of DNFs. -/
def seqQ (h : (Nat -> Option Bool) -> DT) (k fuel : Nat) : List DNF -> (Nat -> Option Bool) -> DT
  | [], rho => h rho
  | D :: Ds, rho => procQ k D (fun r => seqQ h k fuel Ds r) fuel rho

theorem full_path : forall (vs : List Nat) (p : List (Nat × Bool)) (c : Bool), Follows p (full vs) (.leaf c) ->
    fsts p = vs
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => nomatch h
  | _ :: _, [], _, h => nomatch h
  | v :: vs, (w, b) :: p, c, h => by
    obtain ⟨ew, h'⟩ := h
    have hp : fsts p = vs := by
      cases b with
      | true => exact full_path vs p c h'
      | false => exact full_path vs p c h'
    show w :: fsts p = v :: vs
    rw [ew, hp]

theorem seqQ_nil (h : (Nat -> Option Bool) -> DT) (k fuel : Nat) (rho : Nat -> Option Bool) :
    seqQ h k fuel [] rho = h rho := rfl

theorem seqQ_cons (h : (Nat -> Option Bool) -> DT) (k fuel : Nat) (D : DNF) (Ds : List DNF)
    (rho : Nat -> Option Bool) : seqQ h k fuel (D :: Ds) rho = procQ k D (fun r => seqQ h k fuel Ds r) fuel rho := rfl

theorem procQ_zero (k : Nat) (D : DNF) (cont : (Nat -> Option Bool) -> DT) (rho : Nat -> Option Bool) :
    procQ k D cont 0 rho = cont rho := rfl

theorem procQ_succ (k : Nat) (D : DNF) (cont : (Nat -> Option Bool) -> DT) (f : Nat) (rho : Nat -> Option Bool) :
    procQ k D cont (f + 1) rho = stepK (Nat.ble (ht (ct D rho)) k) (cont rho)
      (graft (fun r => procQ k D cont f r) (full (fsts (lpath (ct D rho)))) rho) := rfl

end Found.Pnp572

#print axioms Found.Pnp572.full_path
#print axioms Found.Pnp572.seqQ_nil
#print axioms Found.Pnp572.seqQ_cons
#print axioms Found.Pnp572.procQ_zero
#print axioms Found.Pnp572.procQ_succ
