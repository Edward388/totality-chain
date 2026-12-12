/-
  T333 piece Mot8. found/Mot8 -- affine charts of projective varieties (definition ladder toward
  intersection numbers, the standard conjectures and motives).

  The chart U_j = {x_j /= 0} of P^n is affine n-space: dehomogenize at j (set x_j = 1), i.e.
  drop the j-th exponent of every term. The chart of a projective variety X is the affine variety
  given by the dehomogenized generators. Local rings at points of U_j are built on these charts
  (Mot9); intersection multiplicities are computed there (Mot10).
    * dropAt, getAt, dehom, AffVar, chart;
    * dehom_add, dropAt_len, tdeg_dropAt.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Mot7

namespace Found.Mot8

open DetChain (CRing)
open Found.Mot1 (Mon Pol tdeg addP)
open Found.Mot2 (PVar)

/-- Drop the j-th entry of an exponent vector. -/
def dropAt : Nat -> Mon -> Mon
  | 0, [] => []
  | _ + 1, [] => []
  | 0, _ :: l => l
  | j + 1, a :: l => a :: dropAt j l

/-- The j-th entry (0 past the end). -/
def getAt : Nat -> Mon -> Nat
  | 0, [] => 0
  | _ + 1, [] => 0
  | 0, a :: _ => a
  | j + 1, _ :: l => getAt j l

section
variable {R : Type} (K : CRing R)

/-- Dehomogenize at j: set x_j = 1. -/
def dehom (j : Nat) (f : Pol R) : Pol R := f.map (fun t => (t.1, dropAt j t.2))

/-- An affine variety in n-space: a list of generators. -/
structure AffVar where
  n : Nat
  gens : List (Pol R)

/-- The chart U_j of X. -/
def chart (X : PVar K) (j : Nat) : AffVar (R := R) where
  n := X.n
  gens := X.gens.map (dehom j)

theorem dehom_add (j : Nat) (f g : Pol R) : dehom j (addP f g) = addP (dehom j f) (dehom j g) :=
  Found.Mot2.map_app' _ f g

end

theorem dropAt_len : forall (j : Nat) (v : Mon), j < v.length -> (dropAt j v).length + 1 = v.length
  | 0, [], h => absurd h (Nat.not_lt_zero _)
  | _ + 1, [], h => absurd h (Nat.not_lt_zero _)
  | 0, _ :: _, _ => rfl
  | j + 1, _ :: l, h => congrArg Nat.succ (dropAt_len j l (Nat.lt_of_succ_lt_succ h))

theorem tdeg_dropAt : forall (j : Nat) (v : Mon), tdeg (dropAt j v) + getAt j v = tdeg v
  | 0, [] => rfl
  | _ + 1, [] => rfl
  | 0, a :: l => Nat.add_comm (tdeg l) a
  | j + 1, a :: l => by
    show (a + tdeg (dropAt j l)) + getAt j l = a + tdeg l
    rw [Nat.add_assoc, tdeg_dropAt j l]

end Found.Mot8

#print axioms Found.Mot8.dehom_add
#print axioms Found.Mot8.dropAt_len
#print axioms Found.Mot8.tdeg_dropAt
