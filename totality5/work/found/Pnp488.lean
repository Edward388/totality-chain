/-
  T330 piece 488. found/Pnp488 -- the region test as a CNF (route W, algorithmic side:
  Impagliazzo, Matthews and Paturi 2012, Section 3: a region is cut out by the unit clauses of its
  path and, for each untargeted DNF, the CNF negating its long paths, which has width k).

  rcF k Ds rho p m collects, for each DNF marked untargeted, the CNF negD of its long-path DNF under
  the restriction fixed by the earlier segments of p (an empty clause when the marks do not fit);
  litC p is the unit clauses of the path. Their conjunction rcAll evaluates to the fixed formula
  agB and regF of Pnp486 (rc_ev).
    * litC, rcF, rcAll;
    * lit_beq, litC_ev, rcF_ev, rc_ev.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp486
import found.Pnp487
import found.Pnp337
import found.Pnp339
import found.Pnp344
import found.Pnp444
import found.Pnp480

namespace Found.Pnp488

open Found.RootComp (CNF evalCNF evalLit)
open Found.Pnp337 (DNF evalDNF negD cnf_negD)
open Found.Pnp339 (ct)
open Found.Pnp344 (updL)
open Found.Pnp444 (longT)
open Found.Pnp480 (beqB)
open Found.Pnp486 (cut agB regF)
open Found.Pnp487 (evalCNF_app)

/-- The unit clauses of a path. -/
def litC : List (Nat × Bool) -> CNF
  | [] => []
  | (w, b) :: p => [(b, w)] :: litC p

/-- The negated long-path CNFs of the untargeted DNFs. -/
def rcF (k : Nat) : List DNF -> (Nat -> Option Bool) -> List (Nat × Bool) -> List Bool -> CNF
  | [], _, _, [] => []
  | [], _, _, _ :: _ => [[]]
  | _ :: _, _, _, [] => [[]]
  | D :: Ds, rho, p, false :: m => negD (longT k (ct D rho)) ++ rcF k Ds rho p m
  | D :: Ds, rho, p, true :: m => rcF k Ds (updL rho (cut (ct D rho) p).1) (cut (ct D rho) p).2 m

/-- The region as one CNF. -/
def rcAll (k : Nat) (Ds : List DNF) (rho : Nat -> Option Bool) (p : List (Nat × Bool)) (m : List Bool) : CNF :=
  litC p ++ rcF k Ds rho p m

theorem lit_beq (a : Nat -> Bool) (w : Nat) : forall b : Bool, evalLit a (b, w) = beqB (a w) b
  | true => by
    show a w = beqB (a w) true
    cases a w <;> rfl
  | false => by
    show (!(a w)) = beqB (a w) false
    cases a w <;> rfl

theorem litC_ev (a : Nat -> Bool) : forall p : List (Nat × Bool), evalCNF a (litC p) = agB a p
  | [] => rfl
  | (w, b) :: p => by
    show ((evalLit a (b, w) || false) && evalCNF a (litC p)) = (beqB (a w) b && agB a p)
    rw [lit_beq a w b, litC_ev a p]
    cases beqB (a w) b <;> rfl

theorem rcF_ev (k : Nat) (a : Nat -> Bool) : forall (Ds : List DNF) (rho : Nat -> Option Bool)
    (p : List (Nat × Bool)) (m : List Bool), evalCNF a (rcF k Ds rho p m) = regF k a Ds rho p m
  | [], _, _, [] => rfl
  | [], _, _, _ :: _ => rfl
  | _ :: _, _, _, [] => rfl
  | D :: Ds, rho, p, false :: m => by
    show evalCNF a (negD (longT k (ct D rho)) ++ rcF k Ds rho p m) =
      (!evalDNF a (longT k (ct D rho)) && regF k a Ds rho p m)
    rw [evalCNF_app, cnf_negD, rcF_ev k a Ds rho p m]
  | D :: Ds, rho, p, true :: m =>
    rcF_ev k a Ds (updL rho (cut (ct D rho) p).1) (cut (ct D rho) p).2 m

theorem rc_ev (k : Nat) (a : Nat -> Bool) (Ds : List DNF) (rho : Nat -> Option Bool)
    (p : List (Nat × Bool)) (m : List Bool) :
    evalCNF a (rcAll k Ds rho p m) = (agB a p && regF k a Ds rho p m) := by
  show evalCNF a (litC p ++ rcF k Ds rho p m) = _
  rw [evalCNF_app, litC_ev, rcF_ev]

end Found.Pnp488

#print axioms Found.Pnp488.lit_beq
#print axioms Found.Pnp488.litC_ev
#print axioms Found.Pnp488.rcF_ev
#print axioms Found.Pnp488.rc_ev
