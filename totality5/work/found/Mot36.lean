/-
  T333 piece Mot36. found/Mot36 -- the diagonal of a projective variety as a correspondence
  (definition ladder toward the standard conjectures: the Kuenneth components of the diagonal).

  In the Segre coordinates z_(i (n+1) + j) = x_i y_j of X x X the diagonal is cut out, inside
  X x X, by the linear forms z_ij - z_ji (symGen): x_i y_j = x_j y_i says that (x) and (y) are
  proportional. They are homogeneous of degree 1 (allD_symGen), so the diagonal is a closed
  subvariety of X x X (diag) and a correspondence from X to itself, composed with others by
  Mot35 CompNum.
    * symGen, symGens, diagGens, diag; allD_symGen, homog_sym, diag_sub.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Mot35

namespace Found.Mot36

open DetChain (CRing)
open Found.Mot1 (Pol Homog)
open Found.Mot2 (PVar)
open Found.Mot3 (IdSub Sub)
open Found.Mot5 (AllD homog_of_terms)
open Found.Mot6 (zvec pairs tdeg_zvec prodGens mem_map')
open Found.Mot7 (prodV homog_prod inId_mem)
open Found.Mot33 (mem_app_l mem_app_r homog_app)

section
variable {R : Type} (K : CRing R)

/-- z_(i m1 + j) - z_(j m1 + i). -/
def symGen (w m1 i j : Nat) : Pol R :=
  [(K.one, zvec w [i * m1 + j]), (K.neg K.one, zvec w [j * m1 + i])]

theorem allD_symGen (w m1 i j : Nat) : AllD 1 (symGen K w m1 i j) :=
  And.intro (tdeg_zvec w _) (And.intro (tdeg_zvec w _) True.intro)

def symGens (w m1 : Nat) : List (Pol R) := (pairs m1 m1).map (fun p => symGen K w m1 p.1 p.2)

theorem homog_sym (w m1 : Nat) : forall g, g ∈ symGens K w m1 -> Exists fun d => Homog K d g := by
  intro g hg
  have ⟨p, _, e⟩ := mem_map' _ g _ hg
  rw [<- e]
  exact Exists.intro 1 (homog_of_terms K 1 _ (allD_symGen K w m1 p.1 p.2))

def diagGens (X : PVar K) : List (Pol R) :=
  prodGens K X X ++ symGens K ((X.n + 1) * (X.n + 1)) (X.n + 1)

/-- The diagonal of X, a closed subvariety of X x X. -/
def diag (X : PVar K) : Sub K (prodV K X X) where
  gens := diagGens K X
  homog := homog_app K _ _ (homog_prod K X X) (homog_sym K _ _)
  contains := fun h hh => inId_mem K h _ (mem_app_l h _ _ hh)

/-- The linear forms z_ij - z_ji lie in the ideal of the diagonal. -/
theorem diag_sub (X : PVar K) : IdSub K (symGens K ((X.n + 1) * (X.n + 1)) (X.n + 1)) (diag K X).gens :=
  fun g hg => inId_mem K g _ (mem_app_r g _ _ hg)

end

end Found.Mot36

#print axioms Found.Mot36.allD_symGen
#print axioms Found.Mot36.homog_sym
#print axioms Found.Mot36.diag
#print axioms Found.Mot36.diag_sub
