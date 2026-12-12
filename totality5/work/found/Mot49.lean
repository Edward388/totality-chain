/-
  T333 piece Mot49. found/Mot49 -- morphisms of numerical motives, the zero motive and zero
  morphisms (definition ladder toward Open/Motives).

  A correspondence f from X to Y is a morphism from the numerical motive (X, p) to (Y, q) when
  f o p and q o f have the same numbers as f against every test, wherever they exist (MotHom, with
  Mot39 CompC and Mot48 IntCorr compared as differences). The empty correspondence is a projector
  (proj_nil), giving the zero motive on any variety (zeroMot), and it is a morphism between any two
  numerical motives (hom_nil): the Hom groups of Mot47 contain zero.
    * SameNum, MotHom, zeroMot; compC_nil_l, compRow_nil, compC_nil_r, intCorr_nil, proj_nil, hom_nil.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Mot48

namespace Found.Mot49

open Found.Mot1 (Fld)
open Found.Mot2 (PVar)
open Found.Mot3 (Sub)
open Found.Mot7 (prodV)
open Found.Mot39 (CorrC CompRow CompC)
open Found.Mot48 (IntCorr Proj NumMot)

section
variable {R : Type} (F : Fld R)

theorem compC_nil_l (X Y Z : PVar F.toCRing) (G : CorrC F Y Z) (W : Sub F.toCRing (prodV F.toCRing X Z)) (j : Nat)
    (pts : List (List R)) (n : Nat × Nat) (h : CompC F X Y Z G W j pts [] n) : n = (0, 0) := h

theorem compRow_nil (X Y Z : PVar F.toCRing) (c' : (Nat × Nat) × Sub F.toCRing (prodV F.toCRing X Y))
    (W : Sub F.toCRing (prodV F.toCRing X Z)) (j : Nat) (pts : List (List R)) (n : Nat × Nat)
    (h : CompRow F X Y Z c' W j pts [] n) : n = (0, 0) := h

/-- With the empty second argument every row is (0, 0), so the composition is (0, 0). -/
theorem compC_nil_r (X Y Z : PVar F.toCRing) (W : Sub F.toCRing (prodV F.toCRing X Z)) (j : Nat) (pts : List (List R)) :
    forall (G' : CorrC F X Y) (n : Nat × Nat), CompC F X Y Z [] W j pts G' n -> n = (0, 0)
  | [], n, h => h
  | c' :: G', _, h => by
    have ⟨a, r, ha, hr, e⟩ := h
    rw [e, compRow_nil F X Y Z c' W j pts a ha, compC_nil_r X Y Z W j pts G' r hr]
    rfl

theorem intCorr_nil (X Y : PVar F.toCRing) (W : Sub F.toCRing (prodV F.toCRing X Y)) (j : Nat) (pts : List (List R))
    (n : Nat × Nat) (h : IntCorr F X Y W j pts [] n) : n = (0, 0) := h

theorem proj_nil (X : PVar F.toCRing) : Proj F X [] := by
  intro W j pts n m a b
  rw [compC_nil_l F X X X [] W j pts n a, intCorr_nil F X X W j pts m b]

/-- The zero motive on X. -/
def zeroMot (X : PVar F.toCRing) : NumMot F := NumMot.mk X [] (proj_nil F X)

/-- Same numbers (as differences) of a composition and a correspondence, wherever both exist. -/
def SameNum (X Y Z : PVar F.toCRing) (G' : CorrC F X Y) (G : CorrC F Y Z) (f : CorrC F X Z) : Prop :=
  forall (W : Sub F.toCRing (prodV F.toCRing X Z)) (j : Nat) (pts : List (List R)) (n m : Nat × Nat),
    CompC F X Y Z G W j pts G' n -> IntCorr F X Z W j pts f m -> n.1 + m.2 = m.1 + n.2

/-- f is a morphism (X, p) -> (Y, q): f o p = f and q o f = f numerically. -/
def MotHom (M N : NumMot F) (f : CorrC F M.X N.X) : Prop :=
  SameNum F M.X M.X N.X M.p f f /\ SameNum F M.X N.X N.X f N.p f

theorem hom_nil (M N : NumMot F) : MotHom F M N [] := by
  apply And.intro
  · intro W j pts n m a b
    rw [compC_nil_r F M.X M.X N.X W j pts M.p n a, intCorr_nil F M.X N.X W j pts m b]
  · intro W j pts n m a b
    rw [compC_nil_l F M.X N.X N.X N.p W j pts n a, intCorr_nil F M.X N.X W j pts m b]

end

end Found.Mot49

#print axioms Found.Mot49.compC_nil_l
#print axioms Found.Mot49.compRow_nil
#print axioms Found.Mot49.compC_nil_r
#print axioms Found.Mot49.intCorr_nil
#print axioms Found.Mot49.proj_nil
#print axioms Found.Mot49.zeroMot
#print axioms Found.Mot49.hom_nil
