/-
  T333 piece Mot47. found/Mot47 -- the abelian group laws for correspondences under concatenation,
  modulo numerical equivalence (Hom groups of numerical motives).

  Concatenation of correspondence cycles is commutative up to the difference-based numerical
  equivalence of Mot45 (actEqD_comm: the actions of G ++ H and H ++ G are padd a b and padd b a),
  associative on the nose (app_assoc'), with the empty cycle as unit (app_nil'). With Mot45
  actEqD_cancel (inverses) and Mot46 (equivalence, transitive where the middle term acts,
  compatible with ++ and negC) these are the abelian group laws on the classes of correspondences
  that act at every test.
    * app_nil', app_assoc', actEqD_comm, actEqD_assoc, actEqD_nil.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Mot46

namespace Found.Mot47

open Found.Mot1 (Fld)
open Found.Mot2 (PVar)
open Found.Mot39 (padd CorrC)
open Found.Mot43 (ActC actC_unique actC_app)
open Found.Mot45 (ActEqD app_split)
open Found.Mot46 (actEqD_refl)

theorem app_nil' {A : Type} : forall l : List A, l ++ [] = l
  | [] => rfl
  | a :: l => congrArg (List.cons a) (app_nil' l)

theorem app_assoc' {A : Type} : forall (a b c : List A), (a ++ b) ++ c = a ++ (b ++ c)
  | [], _, _ => rfl
  | x :: a, b, c => congrArg (List.cons x) (app_assoc' a b c)

section
variable {R : Type} (F : Fld R)

theorem actEqD_comm (X Y : PVar F.toCRing) (G H : CorrC F X Y) : ActEqD F X Y (G ++ H) (H ++ G) := by
  intro Z W j pts n1 n2 a1 a2
  have ⟨⟨g, hg⟩, ⟨k, hk⟩⟩ := app_split F X Y Z W j pts G H n1 a1
  rw [actC_unique F X Y Z W j pts _ n1 _ a1 (actC_app F X Y Z W j pts G H g k hg hk),
    actC_unique F X Y Z W j pts _ n2 _ a2 (actC_app F X Y Z W j pts H G k g hk hg)]
  show g.1 + k.1 + (k.2 + g.2) = k.1 + g.1 + (g.2 + k.2)
  rw [Nat.add_comm g.1 k.1, Nat.add_comm k.2 g.2]

theorem actEqD_assoc (X Y : PVar F.toCRing) (G H K : CorrC F X Y) : ActEqD F X Y ((G ++ H) ++ K) (G ++ (H ++ K)) := by
  rw [app_assoc']
  exact actEqD_refl F X Y _

theorem actEqD_nil (X Y : PVar F.toCRing) (G : CorrC F X Y) : ActEqD F X Y (G ++ []) G := by
  rw [app_nil']
  exact actEqD_refl F X Y _

end

end Found.Mot47

#print axioms Found.Mot47.app_nil'
#print axioms Found.Mot47.app_assoc'
#print axioms Found.Mot47.actEqD_comm
#print axioms Found.Mot47.actEqD_assoc
#print axioms Found.Mot47.actEqD_nil
