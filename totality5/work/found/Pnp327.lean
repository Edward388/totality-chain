/-
  T330 piece 327. found/Pnp327 -- a branching algorithm for CNF satisfiability over partial
  assignments: definitions and the count of free variables (route W, algorithmic side:
  satisfiability of 3-CNF faster than exhaustive search).

  A partial assignment rho sends a variable to some value or to none (unassigned); upd sets one
  variable. A clause is satisfied under rho when one of its literals has its value (clSat); its
  open literals are the unassigned ones (uns). The algorithm (Monien--Speckenmeyer) takes the
  first clause not yet satisfied (firstOpen); if there is none it accepts, otherwise it branches
  over the open literals l_1, l_2, ...: l_1 true; l_1 false and l_2 true; ...; when every open
  literal is false the clause is falsified and the branch rejects (solveW, solve, with fuel). The
  number of leaves of the search is lv. The number of free variables below n is free; setting a
  free variable v < n lowers it by one (free_upd), and setting variables at or beyond n does not
  change it (free_congr).
    * upd, isNone, free, litTrue, clSat, uns, firstOpen, solveW, solve, lvW, lv;
    * beq_ne, beq_gt, upd_same, upd_other, free_congr, free_upd.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp326

namespace Found.Pnp327

open Found.RootComp (Lit Clause CNF)
open Found.Pnp62 (beqB)

/-- Set variable v to b. -/
def upd (rho : Nat -> Option Bool) (v : Nat) (b : Bool) : Nat -> Option Bool :=
  fun w => match Nat.beq w v with
    | true => some b
    | false => rho w

def isNone : Option Bool -> Nat
  | none => 1
  | some _ => 0

/-- The number of unassigned variables below n. -/
def free (rho : Nat -> Option Bool) : Nat -> Nat
  | 0 => 0
  | n + 1 => free rho n + isNone (rho n)

/-- The literal l is true under rho. -/
def litTrue (rho : Nat -> Option Bool) (l : Lit) : Bool :=
  match rho l.2 with
  | some b => beqB b l.1
  | none => false

def clSat (rho : Nat -> Option Bool) : Clause -> Bool
  | [] => false
  | l :: c => litTrue rho l || clSat rho c

/-- The open (unassigned) literals of a clause. -/
def uns (rho : Nat -> Option Bool) : Clause -> Clause
  | [] => []
  | l :: c => match rho l.2 with
    | none => l :: uns rho c
    | some _ => uns rho c

/-- The first clause not satisfied under rho. -/
def firstOpen (rho : Nat -> Option Bool) : CNF -> Option Clause
  | [] => none
  | C :: F => match clSat rho C with
    | true => firstOpen rho F
    | false => some C

/-- Branch over the open literals: l true, or l false and the rest. -/
def solveW (s : (Nat -> Option Bool) -> Bool) (rho : Nat -> Option Bool) : Clause -> Bool
  | [] => false
  | l :: ls => s (upd rho l.2 l.1) || solveW s (upd rho l.2 (!l.1)) ls

def solve (F : CNF) : Nat -> (Nat -> Option Bool) -> Bool
  | 0, _ => false
  | t + 1, rho => match firstOpen rho F with
    | none => true
    | some C => solveW (solve F t) rho (uns rho C)

/-- Leaves of the branching. -/
def lvW (c : (Nat -> Option Bool) -> Nat) (rho : Nat -> Option Bool) : Clause -> Nat
  | [] => 1
  | l :: ls => c (upd rho l.2 l.1) + lvW c (upd rho l.2 (!l.1)) ls

def lv (F : CNF) : Nat -> (Nat -> Option Bool) -> Nat
  | 0, _ => 1
  | t + 1, rho => match firstOpen rho F with
    | none => 1
    | some C => lvW (lv F t) rho (uns rho C)

theorem beq_ne : forall w v : Nat, w < v -> Nat.beq w v = false
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | w + 1, v + 1, h => beq_ne w v (Nat.lt_of_succ_lt_succ h)

theorem beq_gt : forall w v : Nat, v < w -> Nat.beq w v = false
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _ => rfl
  | w + 1, v + 1, h => beq_gt w v (Nat.lt_of_succ_lt_succ h)

theorem upd_same (rho : Nat -> Option Bool) (v : Nat) (b : Bool) : upd rho v b v = some b := by
  show (match Nat.beq v v with | true => some b | false => rho v) = some b
  rw [Found.Pnp10.beq_refl v]

theorem upd_other (rho : Nat -> Option Bool) (v w : Nat) (b : Bool) (h : Nat.beq w v = false) : upd rho v b w = rho w := by
  show (match Nat.beq w v with | true => some b | false => rho w) = rho w
  rw [h]

theorem free_congr (rho sigma : Nat -> Option Bool) : forall n, (forall w, w < n -> rho w = sigma w) -> free rho n = free sigma n
  | 0, _ => rfl
  | n + 1, h => by
    show free rho n + isNone (rho n) = free sigma n + isNone (sigma n)
    rw [free_congr rho sigma n (fun w hw => h w (Nat.lt_trans hw (Nat.lt_succ_self n))), h n (Nat.lt_succ_self n)]

theorem free_upd (rho : Nat -> Option Bool) (v : Nat) (b : Bool) (hv : rho v = none) :
    forall n, v < n -> free (upd rho v b) n + 1 = free rho n
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
    show free (upd rho v b) n + isNone (upd rho v b n) + 1 = free rho n + isNone (rho n)
    cases Nat.lt_or_ge v n with
    | inl hl =>
      rw [upd_other rho v n b (beq_gt n v hl), Nat.add_right_comm, free_upd rho v b hv n hl]
    | inr hg =>
      have e : v = n := Nat.le_antisymm (Nat.le_of_lt_succ h) hg
      rw [<- e, upd_same, hv]
      show free (upd rho v b) v + 0 + 1 = free rho v + 1
      rw [free_congr (upd rho v b) rho v (fun w hw => upd_other rho v w b (beq_ne w v hw))]

end Found.Pnp327

#print axioms Found.Pnp327.beq_ne
#print axioms Found.Pnp327.beq_gt
#print axioms Found.Pnp327.upd_same
#print axioms Found.Pnp327.upd_other
#print axioms Found.Pnp327.free_congr
#print axioms Found.Pnp327.free_upd
