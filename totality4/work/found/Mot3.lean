/-
  T333 piece Mot3. found/Mot3 -- closed subvarieties, irreducibility and algebraic cycles
  (definition ladder toward the standard conjectures and motives).

  A closed subvariety of a projective variety X (Mot2.PVar) is given by homogeneous generators whose
  ideal contains the generators of X. It is irreducible when its ideal is a proper prime ideal:
  1 is not in it, and a product in it has a factor in it. Two generator lists give the same
  subvariety when each ideal contains the generators of the other. An algebraic cycle on X is a
  finite formal integer combination of irreducible closed subvarieties.
    * IdSub, IdEq, Sub, Irr, Cycle, cycAdd, cycNeg;
    * idSub_nil.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Mot2

namespace Found.Mot3

open DetChain (CRing)
open Found.Mot1 (Pol PEq mulP)
open Found.Mot2 (InId PVar monX)

section
variable {R : Type} (K : CRing R)

/-- Every generator of hs lies in the ideal of gs. -/
def IdSub (hs gs : List (Pol R)) : Prop := forall h, h ∈ hs -> InId K gs h

/-- The same ideal. -/
def IdEq (gs hs : List (Pol R)) : Prop := IdSub K hs gs /\ IdSub K gs hs

/-- A closed subvariety of X: homogeneous generators whose ideal contains the ideal of X. -/
structure Sub (X : PVar K) where
  gens : List (Pol R)
  homog : forall g, g ∈ gens -> Exists fun d => Found.Mot1.Homog K d g
  contains : IdSub K X.gens gens

/-- Irreducible: the ideal is proper and prime. -/
def Irr (X : PVar K) (Z : Sub K X) : Prop :=
  (InId K Z.gens [(K.one, monX (X.n + 1) 0 0)] -> False) /\
  (forall f g : Pol R, InId K Z.gens (mulP K f g) -> InId K Z.gens f \/ InId K Z.gens g)

/-- An algebraic cycle: a formal integer combination of irreducible closed subvarieties. -/
def Cycle (X : PVar K) : Type := List (Int × { Z : Sub K X // Irr K X Z })

def cycAdd (X : PVar K) (a b : Cycle K X) : Cycle K X := List.append a b

def cycNeg (X : PVar K) (a : Cycle K X) : Cycle K X := a.map (fun t => (-t.1, t.2))

/-- The empty list of generators lies in every ideal. -/
theorem idSub_nil (gs : List (Pol R)) : IdSub K [] gs := fun _ h => nomatch h

end

end Found.Mot3

#print axioms Found.Mot3.idSub_nil
