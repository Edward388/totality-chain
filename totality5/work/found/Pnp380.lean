/-
  T330 piece 380. found/Pnp380 -- DNFs and CNFs as unbounded fan-in formulas, and the merging of
  two layers of the same kind (route W, algorithmic side: forty-third piece toward satisfiability
  of bounded-depth circuits).

  A literal (s, v) is the formula lit v s (fmLit); a term is an AND of literals and a DNF an OR of
  terms (fmT, fmD); a clause is an OR of literals and a CNF an AND of clauses (fmCl, fmC). These
  formulas compute the same functions (ev_fmLit, ev_fmT, ev_fmD, ev_fmCl, ev_fmC) and have depth
  at most 2 (depth_fmD, depth_fmC). An AND of ANDs is the AND of the concatenated lists, and an OR
  of ORs is the OR of the concatenated lists (evAnd_cat, evOr_cat): after a good restriction turns
  each DNF of a layer into a CNF (Pnp378), the AND gates of the CNFs merge with the AND gates of the
  layer above, and the depth drops by one.
    * fmLit, fmT, fmD, fmCl, fmC, catL;
    * and_assoc', or_assoc', ev_fmLit, ev_fmT, ev_fmD, ev_fmCl, ev_fmC, evAnd_app, evOr_app,
      evAnd_cat, evOr_cat, depthL_lits, depth_fmT, depth_fmCl, depthL_le1, depth_fmD, depth_fmC.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp379

namespace Found.Pnp380

open Found.RootComp (Lit Clause CNF evalLit evalClause evalCNF)
open Found.Pnp337 (Term DNF evalTerm evalDNF)
open Found.Pnp132 (Fm ev evOr evAnd litv depth depthL)
open Found.Pnp379 (max_le')

/-- A literal (sign, variable) as a formula. -/
def fmLit (l : Lit) : Fm := .lit l.2 l.1

/-- A term as an AND of literals. -/
def fmT (t : Term) : Fm := .andL (t.map fmLit)

/-- A DNF as an OR of terms. -/
def fmD (D : DNF) : Fm := .orL (D.map fmT)

/-- A clause as an OR of literals. -/
def fmCl (c : Clause) : Fm := .orL (c.map fmLit)

/-- A CNF as an AND of clauses. -/
def fmC (C : CNF) : Fm := .andL (C.map fmCl)

/-- Concatenation of a list of lists. -/
def catL : List (List Fm) -> List Fm
  | [] => []
  | l :: ls => l ++ catL ls

theorem and_assoc' : forall x y z : Bool, ((x && y) && z) = (x && (y && z))
  | true, _, _ => rfl
  | false, _, _ => rfl

theorem or_assoc' : forall x y z : Bool, ((x || y) || z) = (x || (y || z))
  | true, _, _ => rfl
  | false, _, _ => rfl

theorem ev_fmLit (a : Nat -> Bool) : forall l : Lit, ev a (fmLit l) = evalLit a l
  | (true, _) => rfl
  | (false, _) => rfl

theorem ev_fmT (a : Nat -> Bool) : forall t : Term, evAnd a (t.map fmLit) = evalTerm a t
  | [] => rfl
  | l :: t => by
    show (ev a (fmLit l) && evAnd a (t.map fmLit)) = (evalLit a l && evalTerm a t)
    rw [ev_fmLit a l, ev_fmT a t]

theorem ev_fmD (a : Nat -> Bool) : forall D : DNF, ev a (fmD D) = evalDNF a D
  | [] => rfl
  | t :: D => by
    show (evAnd a (t.map fmLit) || ev a (fmD D)) = (evalTerm a t || evalDNF a D)
    rw [ev_fmT a t, ev_fmD a D]

theorem ev_fmCl (a : Nat -> Bool) : forall c : Clause, evOr a (c.map fmLit) = evalClause a c
  | [] => rfl
  | l :: c => by
    show (ev a (fmLit l) || evOr a (c.map fmLit)) = (evalLit a l || evalClause a c)
    rw [ev_fmLit a l, ev_fmCl a c]

theorem ev_fmC (a : Nat -> Bool) : forall C : CNF, ev a (fmC C) = evalCNF a C
  | [] => rfl
  | c :: C => by
    show (evOr a (c.map fmLit) && ev a (fmC C)) = (evalClause a c && evalCNF a C)
    rw [ev_fmCl a c, ev_fmC a C]

theorem evAnd_app (a : Nat -> Bool) : forall l m : List Fm, evAnd a (l ++ m) = (evAnd a l && evAnd a m)
  | [], _ => rfl
  | f :: l, m => by
    show (ev a f && evAnd a (l ++ m)) = ((ev a f && evAnd a l) && evAnd a m)
    rw [evAnd_app a l m, and_assoc']

theorem evOr_app (a : Nat -> Bool) : forall l m : List Fm, evOr a (l ++ m) = (evOr a l || evOr a m)
  | [], _ => rfl
  | f :: l, m => by
    show (ev a f || evOr a (l ++ m)) = ((ev a f || evOr a l) || evOr a m)
    rw [evOr_app a l m, or_assoc']

/-- An AND of ANDs is the AND of the concatenation. -/
theorem evAnd_cat (a : Nat -> Bool) : forall ls : List (List Fm),
    evAnd a (ls.map Fm.andL) = evAnd a (catL ls)
  | [] => rfl
  | l :: ls => by
    show (evAnd a l && evAnd a (ls.map Fm.andL)) = evAnd a (l ++ catL ls)
    rw [evAnd_cat a ls, evAnd_app]

/-- An OR of ORs is the OR of the concatenation. -/
theorem evOr_cat (a : Nat -> Bool) : forall ls : List (List Fm),
    evOr a (ls.map Fm.orL) = evOr a (catL ls)
  | [] => rfl
  | l :: ls => by
    show (evOr a l || evOr a (ls.map Fm.orL)) = evOr a (l ++ catL ls)
    rw [evOr_cat a ls, evOr_app]

/-- A list of literal formulas has depth 0. -/
theorem depthL_lits : forall t : List Lit, depthL (t.map fmLit) = 0
  | [] => rfl
  | l :: t => by
    show Nat.max 0 (depthL (t.map fmLit)) = 0
    rw [depthL_lits t]
    rfl

theorem depth_fmT (t : Term) : depth (fmT t) = 1 := by
  show depthL (t.map fmLit) + 1 = 1
  rw [depthL_lits t]

theorem depth_fmCl (c : Clause) : depth (fmCl c) = 1 := by
  show depthL (c.map fmLit) + 1 = 1
  rw [depthL_lits c]

/-- A list of formulas each of depth at most 1 has depth at most 1. -/
theorem depthL_le1 (g : List Lit -> Fm) (hg : forall t, depth (g t) = 1) :
    forall D : List (List Lit), depthL (D.map g) <= 1
  | [] => Nat.zero_le 1
  | t :: D => max_le' _ _ 1 (Nat.le_of_eq (hg t)) (depthL_le1 g hg D)

theorem depth_fmD (D : DNF) : depth (fmD D) <= 2 :=
  Nat.succ_le_succ (depthL_le1 fmT depth_fmT D)

theorem depth_fmC (C : CNF) : depth (fmC C) <= 2 :=
  Nat.succ_le_succ (depthL_le1 fmCl depth_fmCl C)

end Found.Pnp380

#print axioms Found.Pnp380.and_assoc'
#print axioms Found.Pnp380.or_assoc'
#print axioms Found.Pnp380.ev_fmLit
#print axioms Found.Pnp380.ev_fmT
#print axioms Found.Pnp380.ev_fmD
#print axioms Found.Pnp380.ev_fmCl
#print axioms Found.Pnp380.ev_fmC
#print axioms Found.Pnp380.evAnd_app
#print axioms Found.Pnp380.evOr_app
#print axioms Found.Pnp380.evAnd_cat
#print axioms Found.Pnp380.evOr_cat
#print axioms Found.Pnp380.depthL_lits
#print axioms Found.Pnp380.depth_fmT
#print axioms Found.Pnp380.depth_fmCl
#print axioms Found.Pnp380.depthL_le1
#print axioms Found.Pnp380.depth_fmD
#print axioms Found.Pnp380.depth_fmC
