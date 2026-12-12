/-
  T330 piece 539. found/Pnp539 -- a CNF restricted by a partial assignment and renamed to the free
  variables (route W, algorithmic side: Impagliazzo, Matthews and Paturi 2012, Section 3; the region
  constraints carried beside the circuit instead of inside it).

  For v : List (Option Bool), rsC v R drops the clauses of R that a fixed literal satisfies, drops
  the fixed literals from the others and renames the free variables by their position among the
  stars of v. Then
      evalCNF c (rsC v R) = evalCNF (extV v c) R                                        (rs_ev),
  every clause of rsC v R is no longer than some clause of R (rs_len) and, if R is on the variables
  below v.length, rsC v R is on the variables below stars v (rs_vb).
    * rsStep, rsCl, rsAdd, rsC, lit_fix, lit_free, or_lc, or_assoc', or_comm', cl_ev, rs_ev, rsCl_len, rs_len,
      rsCl_vb, rs_vb.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp538

namespace Found.Pnp539

open Found.RootComp (Lit Clause CNF evalLit evalClause evalCNF)
open Found.Pnp328 (VB)
open Found.Pnp365 (get)
open Found.Pnp366 (stars)
open Found.Pnp393 (extV freesK posL ext_free freesK_mem posL_lt freesK_len)

/-- One literal of a clause under v. -/
def rsStep (sg : Nat -> Nat) (l : Lit) : Option Bool -> Bool × Clause -> Bool × Clause
  | none, r => (r.1, (l.1, sg l.2) :: r.2)
  | some x, r => (r.1 || evalLit (fun _ => x) l, r.2)

/-- (satisfied by a fixed literal, the free literals renamed). -/
def rsCl (v : List (Option Bool)) : Clause -> Bool × Clause
  | [] => (false, [])
  | l :: c => rsStep (posL (freesK 0 v)) l (get v l.2) (rsCl v c)

def rsAdd : Bool × Clause -> CNF -> CNF
  | (true, _), R => R
  | (false, c), R => c :: R

def rsC (v : List (Option Bool)) : CNF -> CNF
  | [] => []
  | c :: R => rsAdd (rsCl v c) (rsC v R)

theorem lit_fix (e : Nat -> Bool) (x : Bool) (l : Lit) (h : e l.2 = x) :
    evalLit e l = evalLit (fun _ => x) l := by
  cases l with
  | mk s w =>
    cases s with
    | true => exact h
    | false => exact congrArg not h

theorem lit_free (e c : Nat -> Bool) (sg : Nat -> Nat) (l : Lit) (h : e l.2 = c (sg l.2)) :
    evalLit e l = evalLit c (l.1, sg l.2) := by
  cases l with
  | mk s w =>
    cases s with
    | true => exact h
    | false => exact congrArg not h

theorem or_lc : forall x y z : Bool, (x || (y || z)) = (y || (x || z))
  | true, true, _ => rfl
  | true, false, _ => rfl
  | false, true, _ => rfl
  | false, false, _ => rfl

theorem or_assoc' : forall x y z : Bool, (x || (y || z)) = ((x || y) || z)
  | true, _, _ => rfl
  | false, _, _ => rfl

theorem or_comm' : forall x y : Bool, (x || y) = (y || x)
  | true, true => rfl
  | true, false => rfl
  | false, true => rfl
  | false, false => rfl

theorem cl_ev (v : List (Option Bool)) (c : Nat -> Bool) : forall cl : Clause,
    evalClause (extV v c) cl = ((rsCl v cl).1 || evalClause c (rsCl v cl).2)
  | [] => rfl
  | l :: cl => by
    have ih := cl_ev v c cl
    show (evalLit (extV v c) l || evalClause (extV v c) cl) =
      ((rsStep (posL (freesK 0 v)) l (get v l.2) (rsCl v cl)).1 ||
        evalClause c (rsStep (posL (freesK 0 v)) l (get v l.2) (rsCl v cl)).2)
    rw [ih]
    cases e : get v l.2 with
    | none =>
      have hl := lit_free (extV v c) c (posL (freesK 0 v)) l (ext_free v c l.2 e)
      show (evalLit (extV v c) l || ((rsCl v cl).1 || evalClause c (rsCl v cl).2)) =
        ((rsCl v cl).1 || (evalLit c (l.1, posL (freesK 0 v) l.2) || evalClause c (rsCl v cl).2))
      rw [hl]
      exact or_lc _ _ _
    | some x =>
      have hx : extV v c l.2 = x := by
        show Found.Pnp393.optD (get v l.2) _ = x
        rw [e]
        rfl
      have hl := lit_fix (extV v c) x l hx
      show (evalLit (extV v c) l || ((rsCl v cl).1 || evalClause c (rsCl v cl).2)) =
        (((rsCl v cl).1 || evalLit (fun _ => x) l) || evalClause c (rsCl v cl).2)
      rw [hl, or_comm' ((rsCl v cl).1) (evalLit (fun _ => x) l)]
      exact or_assoc' _ _ _

/-- The restricted CNF has the value of R at the extended assignment. -/
theorem rs_ev (v : List (Option Bool)) (c : Nat -> Bool) : forall R : CNF,
    evalCNF c (rsC v R) = evalCNF (extV v c) R
  | [] => rfl
  | cl :: R => by
    have ih := rs_ev v c R
    show evalCNF c (rsAdd (rsCl v cl) (rsC v R)) = (evalClause (extV v c) cl && evalCNF (extV v c) R)
    rw [cl_ev v c cl, <- ih]
    generalize rsCl v cl = q
    cases q with
    | mk s cl' =>
      cases s with
      | true => rfl
      | false => rfl

theorem rsCl_len (v : List (Option Bool)) : forall cl : Clause, (rsCl v cl).2.length <= cl.length
  | [] => Nat.le_refl 0
  | l :: cl => by
    have ih := rsCl_len v cl
    show (rsStep (posL (freesK 0 v)) l (get v l.2) (rsCl v cl)).2.length <= cl.length + 1
    cases get v l.2 with
    | none => exact Nat.succ_le_succ ih
    | some _ => exact Nat.le_trans ih (Nat.le_succ _)

/-- Every clause of rsC v R is no longer than some clause of R. -/
theorem rs_len (v : List (Option Bool)) (w : Nat) : forall R : CNF, (forall c, c ∈ R -> c.length <= w) ->
    forall c, c ∈ rsC v R -> c.length <= w
  | [], _, _, h => nomatch h
  | cl :: R, hR, c, h => by
    have ih := rs_len v w R (fun c' h' => hR c' (List.Mem.tail _ h'))
    have hc : (rsCl v cl).2.length <= w := Nat.le_trans (rsCl_len v cl) (hR cl (List.Mem.head _))
    revert h hc
    show c ∈ rsAdd (rsCl v cl) (rsC v R) -> (rsCl v cl).2.length <= w -> c.length <= w
    generalize rsCl v cl = q
    cases q with
    | mk s cl' =>
      cases s with
      | true => exact fun h _ => ih c h
      | false =>
        intro h hc
        cases h with
        | head => exact hc
        | tail _ h' => exact ih c h'

theorem rsCl_vb (v : List (Option Bool)) : forall cl : Clause, VB v.length cl -> VB (stars v) (rsCl v cl).2
  | [], _ => fun _ h => nomatch h
  | l :: cl, hv => by
    have ih := rsCl_vb v cl (fun l' h' => hv l' (List.Mem.tail _ h'))
    show VB (stars v) (rsStep (posL (freesK 0 v)) l (get v l.2) (rsCl v cl)).2
    cases e : get v l.2 with
    | none =>
      show VB (stars v) ((l.1, posL (freesK 0 v) l.2) :: (rsCl v cl).2)
      intro l' h'
      cases h' with
      | head =>
        have m := freesK_mem 0 v l.2 e (hv l (List.Mem.head _))
        rw [Nat.zero_add] at m
        have p := posL_lt (freesK 0 v) l.2 m
        rw [freesK_len] at p
        exact p
      | tail _ h'' => exact ih l' h''
    | some _ => exact ih

/-- The restricted CNF is on the stars of v. -/
theorem rs_vb (v : List (Option Bool)) : forall R : CNF, (forall c, c ∈ R -> VB v.length c) ->
    forall c, c ∈ rsC v R -> VB (stars v) c
  | [], _, _, h => nomatch h
  | cl :: R, hR, c, h => by
    have ih := rs_vb v R (fun c' h' => hR c' (List.Mem.tail _ h'))
    have hc := rsCl_vb v cl (hR cl (List.Mem.head _))
    revert h hc
    show c ∈ rsAdd (rsCl v cl) (rsC v R) -> VB (stars v) (rsCl v cl).2 -> VB (stars v) c
    generalize rsCl v cl = q
    cases q with
    | mk s cl' =>
      cases s with
      | true => exact fun h _ => ih c h
      | false =>
        intro h hc
        cases h with
        | head => exact hc
        | tail _ h' => exact ih c h'

end Found.Pnp539

#print axioms Found.Pnp539.lit_fix
#print axioms Found.Pnp539.lit_free
#print axioms Found.Pnp539.or_lc
#print axioms Found.Pnp539.or_assoc'
#print axioms Found.Pnp539.or_comm'
#print axioms Found.Pnp539.cl_ev
#print axioms Found.Pnp539.rs_ev
#print axioms Found.Pnp539.rsCl_len
#print axioms Found.Pnp539.rs_len
#print axioms Found.Pnp539.rsCl_vb
#print axioms Found.Pnp539.rs_vb
