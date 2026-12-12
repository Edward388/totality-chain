/-
  T330 piece 845. found/Pnp845 -- circuits read only their first inputs; the brute-force
  satisfiability check (route (a)-3: the baseline that a fast check of a violation circuit must
  beat is trying all 2^n assignments of the n inputs it reads).

  ReadsLt n C says every input variable of C is below n. Then the wires of C depend only on the
  first n inputs (accC_agree, evalC_agree). pref x n lists x 0, ..., x (n - 1), and asg (pref x n)
  agrees with x below n (asg_pref). So a wire of C is false on every input exactly when it is false
  on asg y for every y in allBits n (unsat_iff_all).
    * varsLt, ReadsLt, pref; ev_agree, accC_agree, evalC_agree, len_pref, asg_pref, unsat_iff_all.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp836
import found.Pnp191
import found.Pnp8

namespace Found.Pnp845

open Found.Pnp314 (FmV evV)
open Found.Pnp679 (Circ rdW rdV accC evalC)
open Found.Pnp191 (asg)
open Found.Pnp8 (allBits InL allBits_complete)

def varsLt (n : Nat) : FmV (Sum Nat Nat) -> Prop
  | .var (.inl j) => j < n
  | .var (.inr _) => True
  | .cst _ => True
  | .neg f => varsLt n f
  | .and f g => varsLt n f /\ varsLt n g
  | .or f g => varsLt n f /\ varsLt n g

def ReadsLt (n : Nat) : Circ -> Prop
  | [] => True
  | g :: C => varsLt n g /\ ReadsLt n C

theorem ev_agree (n : Nat) (x y : Nat -> Bool) (hxy : forall i, i < n -> x i = y i) (vs : List Bool) :
    forall f : FmV (Sum Nat Nat), varsLt n f -> evV (rdV x vs) f = evV (rdV y vs) f
  | .var (.inl j), h => hxy j h
  | .var (.inr _), _ => rfl
  | .cst _, _ => rfl
  | .neg f, h => congrArg (fun z => !z) (ev_agree n x y hxy vs f h)
  | .and f g, h => by
    show (evV (rdV x vs) f && evV (rdV x vs) g) = (evV (rdV y vs) f && evV (rdV y vs) g)
    rw [ev_agree n x y hxy vs f h.1, ev_agree n x y hxy vs g h.2]
  | .or f g, h => by
    show (evV (rdV x vs) f || evV (rdV x vs) g) = (evV (rdV y vs) f || evV (rdV y vs) g)
    rw [ev_agree n x y hxy vs f h.1, ev_agree n x y hxy vs g h.2]

theorem accC_agree (n : Nat) (x y : Nat -> Bool) (hxy : forall i, i < n -> x i = y i) :
    forall (vs : List Bool) (C : Circ), ReadsLt n C -> accC x vs C = accC y vs C
  | _, [], _ => rfl
  | vs, g :: C, h => by
    show accC x (vs ++ [evV (rdV x vs) g]) C = accC y (vs ++ [evV (rdV y vs) g]) C
    rw [ev_agree n x y hxy vs g h.1]
    exact accC_agree n x y hxy _ C h.2

theorem evalC_agree (n : Nat) (x y : Nat -> Bool) (hxy : forall i, i < n -> x i = y i) (C : Circ) (h : ReadsLt n C) :
    evalC x C = evalC y C :=
  accC_agree n x y hxy [] C h

/-- The first n values of x as a list. -/
def pref (x : Nat -> Bool) : Nat -> List Bool
  | 0 => []
  | n + 1 => x 0 :: pref (fun i => x (i + 1)) n

theorem len_pref : forall (n : Nat) (x : Nat -> Bool), (pref x n).length = n
  | 0, _ => rfl
  | n + 1, x => congrArg (fun z => z + 1) (len_pref n (fun i => x (i + 1)))

theorem asg_pref : forall (n : Nat) (x : Nat -> Bool) (i : Nat), i < n -> asg (pref x n) i = x i
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, _, 0, _ => rfl
  | n + 1, x, i + 1, h => asg_pref n (fun j => x (j + 1)) i (Nat.lt_of_succ_lt_succ h)

theorem unsat_iff_all (n : Nat) (C : Circ) (o : Nat) (h : ReadsLt n C) :
    (forall x : Nat -> Bool, rdW (evalC x C) o = false) <->
      (forall y : List Bool, InL y (allBits n) -> rdW (evalC (asg y) C) o = false) := by
  constructor
  · intro hx y _
    exact hx (asg y)
  · intro hy x
    have hin : InL (pref x n) (allBits n) := by
      have := allBits_complete (pref x n)
      rw [len_pref] at this
      exact this
    have e := evalC_agree n x (asg (pref x n)) (fun i hi => (asg_pref n x i hi).symm) C h
    rw [e]
    exact hy (pref x n) hin

end Found.Pnp845

#print axioms Found.Pnp845.ev_agree
#print axioms Found.Pnp845.accC_agree
#print axioms Found.Pnp845.evalC_agree
#print axioms Found.Pnp845.len_pref
#print axioms Found.Pnp845.asg_pref
#print axioms Found.Pnp845.unsat_iff_all
