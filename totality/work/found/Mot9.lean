/-
  T333 piece Mot9. found/Mot9 -- values of polynomials at points and points of charts (definition
  ladder toward intersection numbers, the standard conjectures and motives).

  A point is a list of coordinates (missing coordinates are 0). The value of a monomial and of a
  polynomial at a point; the value of a sum is the sum of the values. Dehomogenizing at j and
  evaluating at a point of affine n-space is evaluating at the point with 1 inserted at place j
  (evalP_dehom). Hence the points of the chart U_j of X are exactly the points of X with x_j = 1
  (onA_chart, chart_onA).
    * powR, evalM, evalP, insAt, OnA;
    * powR_one, evalP_add, evalM_drop, evalP_dehom, onA_chart, chart_onA.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Mot8

namespace Found.Mot9

open DetChain (CRing)
open Found.Mot1 (Mon Pol addP)
open Found.Mot2 (PVar)
open Found.Mot8 (dropAt dehom AffVar chart)

section
variable {R : Type} (K : CRing R)

def powR (c : R) : Nat -> R
  | 0 => K.one
  | a + 1 => K.mul c (powR c a)

/-- The value of a monomial at a point (missing coordinates are 0). -/
def evalM : Mon -> List R -> R
  | [], _ => K.one
  | a :: v, [] => K.mul (powR K K.zero a) (evalM v [])
  | a :: v, c :: pt => K.mul (powR K c a) (evalM v pt)

/-- The value of a polynomial at a point. -/
def evalP : Pol R -> List R -> R
  | [], _ => K.zero
  | t :: p, pt => K.add (K.mul t.1 (evalM K t.2 pt)) (evalP p pt)

/-- Insert c at place j (padding with zeros). -/
def insAt (c : R) : Nat -> List R -> List R
  | 0, l => c :: l
  | j + 1, [] => K.zero :: insAt c j []
  | j + 1, a :: l => a :: insAt c j l

/-- A point of an affine variety: every generator vanishes. -/
def OnA (V : AffVar (R := R)) (pt : List R) : Prop := forall g, g ∈ V.gens -> evalP K g pt = K.zero

theorem powR_one : forall a : Nat, powR K K.one a = K.one
  | 0 => rfl
  | a + 1 => by
    show K.mul K.one (powR K K.one a) = K.one
    rw [K.one_mul, powR_one a]

theorem evalP_add (pt : List R) : forall p q : Pol R, evalP K (addP p q) pt = K.add (evalP K p pt) (evalP K q pt)
  | [], q => (K.zero_add _).symm
  | t :: p, q => by
    show K.add (K.mul t.1 (evalM K t.2 pt)) (evalP K (addP p q) pt) =
      K.add (K.add (K.mul t.1 (evalM K t.2 pt)) (evalP K p pt)) (evalP K q pt)
    rw [evalP_add pt p q, K.add_assoc]

theorem evalM_drop : forall (j : Nat) (v : Mon) (pt : List R),
    evalM K (dropAt j v) pt = evalM K v (insAt K K.one j pt)
  | 0, [], _ => rfl
  | _ + 1, [], _ => rfl
  | 0, a :: l, pt => by
    show evalM K l pt = K.mul (powR K K.one a) (evalM K l pt)
    rw [powR_one, K.one_mul]
  | j + 1, a :: l, [] => by
    show K.mul (powR K K.zero a) (evalM K (dropAt j l) []) = K.mul (powR K K.zero a) (evalM K l (insAt K K.one j []))
    rw [evalM_drop j l []]
  | j + 1, a :: l, c :: pt => by
    show K.mul (powR K c a) (evalM K (dropAt j l) pt) = K.mul (powR K c a) (evalM K l (insAt K K.one j pt))
    rw [evalM_drop j l pt]

theorem evalP_dehom (j : Nat) (pt : List R) : forall f : Pol R,
    evalP K (dehom j f) pt = evalP K f (insAt K K.one j pt)
  | [] => rfl
  | t :: f => by
    show K.add (K.mul t.1 (evalM K (dropAt j t.2) pt)) (evalP K (dehom j f) pt) =
      K.add (K.mul t.1 (evalM K t.2 (insAt K K.one j pt))) (evalP K f (insAt K K.one j pt))
    rw [evalM_drop, evalP_dehom j pt f]

/-- A point of X with x_j = 1 gives a point of the chart U_j. -/
theorem onA_chart (X : PVar K) (j : Nat) (pt : List R)
    (h : forall g, g ∈ X.gens -> evalP K g (insAt K K.one j pt) = K.zero) : OnA K (chart K X j) pt := by
  intro g hg
  have ⟨f, hf, e⟩ := Found.Mot6.mem_map' (dehom j) g X.gens hg
  rw [<- e, evalP_dehom]
  exact h f hf

/-- A point of the chart U_j gives a point of X with x_j = 1. -/
theorem chart_onA (X : PVar K) (j : Nat) (pt : List R) (h : OnA K (chart K X j) pt) :
    forall g, g ∈ X.gens -> evalP K g (insAt K K.one j pt) = K.zero := by
  intro g hg
  rw [<- evalP_dehom]
  exact h (dehom j g) (mem_map_of (dehom j) g X.gens hg)
where mem_map_of {A B : Type} (f : A -> B) (a : A) : forall l : List A, a ∈ l -> f a ∈ l.map f
  | [], h => nomatch h
  | b :: l, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h2 => exact List.Mem.tail (f b) (mem_map_of f a l h2)

end

end Found.Mot9

#print axioms Found.Mot9.powR_one
#print axioms Found.Mot9.evalP_add
#print axioms Found.Mot9.evalM_drop
#print axioms Found.Mot9.evalP_dehom
#print axioms Found.Mot9.onA_chart
#print axioms Found.Mot9.chart_onA
