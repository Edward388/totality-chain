/-
  T330 piece 3023. found/Pnp3023 -- chain 3, step C3-7 s4 (TLA1): formulas as postfix token lists and a stack fold.
  The TL language (Pnp2968) has natural numbers, booleans, lists and pairs but no tree type, so an ACC0 formula AF is
  given to it as its postfix token list tkA f: a token is a pair (tag, argument), tags 0 var, 1 neg, 2 and, 3 or,
  4 mod, 5 empty list, 6 list cons (children first, the cons token pops the head on top of the tail). An algebra
  Alg V names one value for each constructor; runSt folds a token list left to right over a stack of values.
  The fold of the tokens of f pushes the value semA al f of f (run_tkA, by mutual structural induction), so every
  structural function on formulas that is an algebra (size szA, depth dpA: sz_sem, dp_sem) is a stack fold over
  the token list, which a single TL list recursion computes.
    * Alg, tkA, tkAL, popS, stepS, runSt, semA, semL, run_tkA, szAl, dpAl, sz_sem, dp_sem.
  CIC dependence: none.
-/
import found.Pnp815
namespace Found.Pnp3023
set_option autoImplicit false
open Found.Pnp815 (AF AFL dpA dpL szA szL)

/-- an algebra on formulas: one value for each constructor. -/
structure Alg (V : Type) where
  var : Nat -> V
  neg : V -> V
  andG : V -> V
  orG : V -> V
  modG : Nat -> V -> V
  nil : V
  cons : V -> V -> V
  dflt : V

mutual
/-- the postfix tokens of a formula, followed by r. -/
def tkA : AF -> List (Nat × Nat) -> List (Nat × Nat)
  | .var i, r => (0, i) :: r
  | .neg f, r => tkA f ((1, 0) :: r)
  | .andG l, r => tkAL l ((2, 0) :: r)
  | .orG l, r => tkAL l ((3, 0) :: r)
  | .modG m l, r => tkAL l ((4, m) :: r)
def tkAL : AFL -> List (Nat × Nat) -> List (Nat × Nat)
  | .nil, r => (5, 0) :: r
  | .cons f l, r => tkAL l (tkA f ((6, 0) :: r))
end

/-- top of the stack (default on an empty stack). -/
def topS {V : Type} (d : V) : List V -> V
  | [] => d
  | v :: _ => v

def restS {V : Type} : List V -> List V
  | [] => []
  | _ :: s => s

/-- one token. -/
def stepS {V : Type} (al : Alg V) (st : List V) : Nat × Nat -> List V
  | (0, a) => al.var a :: st
  | (1, _) => al.neg (topS al.dflt st) :: restS st
  | (2, _) => al.andG (topS al.dflt st) :: restS st
  | (3, _) => al.orG (topS al.dflt st) :: restS st
  | (4, a) => al.modG a (topS al.dflt st) :: restS st
  | (5, _) => al.nil :: st
  | (6, _) => al.cons (topS al.dflt st) (topS al.dflt (restS st)) :: restS (restS st)
  | (_ + 7, _) => st

/-- the stack fold, left to right. -/
def runSt {V : Type} (al : Alg V) : List V -> List (Nat × Nat) -> List V
  | st, [] => st
  | st, t :: ts => runSt al (stepS al st t) ts

mutual
def semA {V : Type} (al : Alg V) : AF -> V
  | .var i => al.var i
  | .neg f => al.neg (semA al f)
  | .andG l => al.andG (semL al l)
  | .orG l => al.orG (semL al l)
  | .modG m l => al.modG m (semL al l)
def semL {V : Type} (al : Alg V) : AFL -> V
  | .nil => al.nil
  | .cons f l => al.cons (semA al f) (semL al l)
end

mutual
/-- **the fold of the tokens of f pushes the value of f.** -/
theorem run_tkA {V : Type} (al : Alg V) : forall (f : AF) (r : List (Nat × Nat)) (st : List V),
    runSt al st (tkA f r) = runSt al (semA al f :: st) r
  | .var _, _, _ => rfl
  | .neg f, r, st => by
    show runSt al st (tkA f ((1, 0) :: r)) = _
    rw [run_tkA al f]; rfl
  | .andG l, r, st => by
    show runSt al st (tkAL l ((2, 0) :: r)) = _
    rw [run_tkAL al l]; rfl
  | .orG l, r, st => by
    show runSt al st (tkAL l ((3, 0) :: r)) = _
    rw [run_tkAL al l]; rfl
  | .modG _ l, r, st => by
    show runSt al st (tkAL l _) = _
    rw [run_tkAL al l]; rfl
theorem run_tkAL {V : Type} (al : Alg V) : forall (l : AFL) (r : List (Nat × Nat)) (st : List V),
    runSt al st (tkAL l r) = runSt al (semL al l :: st) r
  | .nil, _, _ => rfl
  | .cons f l, r, st => by
    show runSt al st (tkAL l (tkA f ((6, 0) :: r))) = _
    rw [run_tkAL al l, run_tkA al f]; rfl
end

/-- the size algebra. -/
def szAl : Alg Nat :=
  { var := fun _ => 0, neg := fun v => v + 1, andG := fun v => v + 1, orG := fun v => v + 1,
    modG := fun _ v => v + 1, nil := 0, cons := fun a b => a + b, dflt := 0 }

/-- the depth algebra. -/
def dpAl : Alg Nat :=
  { var := fun _ => 0, neg := fun v => v, andG := fun v => v + 1, orG := fun v => v + 1,
    modG := fun _ v => v + 1, nil := 0, cons := fun a b => Nat.max a b, dflt := 0 }

mutual
theorem sz_sem : forall f : AF, szA f = semA szAl f
  | .var _ => rfl
  | .neg f => by show szA f + 1 = semA szAl f + 1; rw [sz_sem f]
  | .andG l => by show szL l + 1 = semL szAl l + 1; rw [szL_sem l]
  | .orG l => by show szL l + 1 = semL szAl l + 1; rw [szL_sem l]
  | .modG _ l => by show szL l + 1 = semL szAl l + 1; rw [szL_sem l]
theorem szL_sem : forall l : AFL, szL l = semL szAl l
  | .nil => rfl
  | .cons f l => by show szA f + szL l = semA szAl f + semL szAl l; rw [sz_sem f, szL_sem l]
end

mutual
theorem dp_sem : forall f : AF, dpA f = semA dpAl f
  | .var _ => rfl
  | .neg f => by show dpA f = semA dpAl f; rw [dp_sem f]
  | .andG l => by show dpL l + 1 = semL dpAl l + 1; rw [dpL_sem l]
  | .orG l => by show dpL l + 1 = semL dpAl l + 1; rw [dpL_sem l]
  | .modG _ l => by show dpL l + 1 = semL dpAl l + 1; rw [dpL_sem l]
theorem dpL_sem : forall l : AFL, dpL l = semL dpAl l
  | .nil => rfl
  | .cons f l => by show Nat.max (dpA f) (dpL l) = Nat.max (semA dpAl f) (semL dpAl l); rw [dp_sem f, dpL_sem l]
end

/-- **size and depth of a formula as stack folds of its tokens.** -/
theorem sz_run (f : AF) : runSt szAl [] (tkA f []) = [szA f] := by
  rw [run_tkA, sz_sem]; rfl

theorem dp_run (f : AF) : runSt dpAl [] (tkA f []) = [dpA f] := by
  rw [run_tkA, dp_sem]; rfl

end Found.Pnp3023

#print axioms Found.Pnp3023.run_tkA
#print axioms Found.Pnp3023.run_tkAL
#print axioms Found.Pnp3023.sz_sem
#print axioms Found.Pnp3023.szL_sem
#print axioms Found.Pnp3023.dp_sem
#print axioms Found.Pnp3023.dpL_sem
#print axioms Found.Pnp3023.sz_run
#print axioms Found.Pnp3023.dp_run
