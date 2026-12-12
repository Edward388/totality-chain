/-
  T333 piece Mot48. found/Mot48 -- projectors and the objects of the category of numerical
  motives (definition ladder toward Open/Motives).

  The intersection number of a correspondence cycle G on X x Y with a test W on X x Y, in a chart,
  adds the numbers of its components with their multiplicities (IntCorr, intCorr_unique). A
  correspondence p from X to X is a numerical projector when p o p and p have the same numbers
  against every test, wherever both exist (Proj: Mot39 CompC of p with p against W, compared as a
  difference with IntCorr p W). A numerical motive is a projective variety with a projector
  (NumMot); from an identity correspondence e the complement 1 - p is e ++ negC p (onePlusMinus).
    * IntCorr, Proj, NumMot, onePlusMinus; intCorr_unique, proj_iff_symm.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Mot47

namespace Found.Mot48

open Found.Mot1 (Fld)
open Found.Mot2 (PVar)
open Found.Mot3 (Sub)
open Found.Mot7 (prodV)
open Found.Mot35 (ProjNum projNum_unique)
open Found.Mot39 (pmul padd CorrC CompC)
open Found.Mot41 (negC)

section
variable {R : Type} (F : Fld R)

/-- The intersection number of a correspondence cycle with a test W on X x Y. -/
def IntCorr (X Y : PVar F.toCRing) (W : Sub F.toCRing (prodV F.toCRing X Y)) (j : Nat) (pts : List (List R)) :
    CorrC F X Y -> Nat × Nat -> Prop
  | [], n => n = (0, 0)
  | c :: G, n => Exists fun k : Nat => Exists fun r : Nat × Nat =>
      ProjNum F (V := prodV F.toCRing X Y) j c.2 W pts k /\ IntCorr X Y W j pts G r /\ n = padd (pmul c.1 (k, 0)) r

theorem intCorr_unique (X Y : PVar F.toCRing) (W : Sub F.toCRing (prodV F.toCRing X Y)) (j : Nat) (pts : List (List R)) :
    forall (G : CorrC F X Y) (n n' : Nat × Nat), IntCorr F X Y W j pts G n -> IntCorr F X Y W j pts G n' -> n = n'
  | [], _, _, h, h' => h.trans h'.symm
  | c :: G, _, _, h, h' => by
    have ⟨k, r, hk, hr, e⟩ := h
    have ⟨k', r', hk', hr', e'⟩ := h'
    rw [e, e', projNum_unique F j c.2 W pts k k' hk hk', intCorr_unique X Y W j pts G r r' hr hr']

/-- p o p and p have the same numbers against every test, wherever both exist. -/
def Proj (X : PVar F.toCRing) (p : CorrC F X X) : Prop :=
  forall (W : Sub F.toCRing (prodV F.toCRing X X)) (j : Nat) (pts : List (List R)) (n m : Nat × Nat),
    CompC F X X X p W j pts p n -> IntCorr F X X W j pts p m -> n.1 + m.2 = m.1 + n.2

/-- Proj, read with the two numbers exchanged. -/
theorem proj_iff_symm (X : PVar F.toCRing) (p : CorrC F X X) :
    Proj F X p <-> forall (W : Sub F.toCRing (prodV F.toCRing X X)) (j : Nat) (pts : List (List R)) (n m : Nat × Nat),
      CompC F X X X p W j pts p n -> IntCorr F X X W j pts p m -> m.1 + n.2 = n.1 + m.2 :=
  Iff.intro (fun h W j pts n m a b => (h W j pts n m a b).symm) (fun h W j pts n m a b => (h W j pts n m a b).symm)

/-- A numerical motive: a variety with a numerical projector. -/
structure NumMot where
  X : PVar F.toCRing
  p : CorrC F X X
  proj : Proj F X p

/-- 1 - p, from an identity correspondence e: e ++ negC p. -/
def onePlusMinus (X : PVar F.toCRing) (e p : CorrC F X X) : CorrC F X X := e ++ negC F p

end

end Found.Mot48

#print axioms Found.Mot48.intCorr_unique
#print axioms Found.Mot48.proj_iff_symm
