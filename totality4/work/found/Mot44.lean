/-
  T333 piece Mot44. found/Mot44 -- numerical equivalence of correspondences by their action on
  cycles (definition ladder toward the category of numerical motives).

  Two correspondence cycles from X to Y are numerically equivalent when they act on cycles with
  the same numbers: for every cycle Z on X, test W on Y, chart and points, their actions (Mot43
  ActC) have the same values (ActEq). This is an equivalence relation (actEq_refl, actEq_symm,
  actEq_trans) and it is compatible with sums: if G1 ~ G2 and H1 ~ H2, and the actions of G1 and
  H1 exist, then G1 ++ H1 ~ G2 ++ H2 at that test (actEq_app_at). The quotient plays the role of
  the Hom group of numerical motives.
    * ActEq; actEq_refl, actEq_symm, actEq_trans, actEq_app_at.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Mot43

namespace Found.Mot44

open Found.Mot1 (Fld)
open Found.Mot2 (PVar)
open Found.Mot3 (Sub)
open Found.Mot39 (padd CorrC)
open Found.Mot43 (ActC actC_unique actC_app)

section
variable {R : Type} (F : Fld R)

/-- The same numbers on every cycle and test. -/
def ActEq (X Y : PVar F.toCRing) (G1 G2 : CorrC F X Y) : Prop :=
  forall (Z : Sub F.toCRing X) (W : Sub F.toCRing Y) (j : Nat) (pts : List (List R)) (n : Nat × Nat),
    ActC F X Y Z W j pts G1 n <-> ActC F X Y Z W j pts G2 n

theorem actEq_refl (X Y : PVar F.toCRing) (G : CorrC F X Y) : ActEq F X Y G G := fun _ _ _ _ _ => Iff.rfl

theorem actEq_symm (X Y : PVar F.toCRing) (G1 G2 : CorrC F X Y) (h : ActEq F X Y G1 G2) : ActEq F X Y G2 G1 :=
  fun Z W j pts n => (h Z W j pts n).symm

theorem actEq_trans (X Y : PVar F.toCRing) (G1 G2 G3 : CorrC F X Y) (h1 : ActEq F X Y G1 G2) (h2 : ActEq F X Y G2 G3) :
    ActEq F X Y G1 G3 :=
  fun Z W j pts n => (h1 Z W j pts n).trans (h2 Z W j pts n)

/-- Compatibility with sums, at a test where the actions of G1 and H1 exist. -/
theorem actEq_app_at (X Y : PVar F.toCRing) (G1 G2 H1 H2 : CorrC F X Y) (hG : ActEq F X Y G1 G2) (hH : ActEq F X Y H1 H2)
    (Z : Sub F.toCRing X) (W : Sub F.toCRing Y) (j : Nat) (pts : List (List R)) (a b : Nat × Nat)
    (ha : ActC F X Y Z W j pts G1 a) (hb : ActC F X Y Z W j pts H1 b) (n : Nat × Nat) :
    ActC F X Y Z W j pts (G1 ++ H1) n -> ActC F X Y Z W j pts (G2 ++ H2) n := by
  intro h
  have s1 := actC_app F X Y Z W j pts G1 H1 a b ha hb
  have e := actC_unique F X Y Z W j pts (G1 ++ H1) n (padd a b) h s1
  rw [e]
  exact actC_app F X Y Z W j pts G2 H2 a b ((hG Z W j pts a).1 ha) ((hH Z W j pts b).1 hb)

end

end Found.Mot44

#print axioms Found.Mot44.actEq_refl
#print axioms Found.Mot44.actEq_symm
#print axioms Found.Mot44.actEq_trans
#print axioms Found.Mot44.actEq_app_at
