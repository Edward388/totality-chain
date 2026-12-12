/-
  T156. found/Coalgebra — coalgebras of an endofunctor F on the category
  parameter C (any E-category), generally.

  * Coalgebras, homomorphisms (identity and composites are homomorphisms).
  * Final coalgebras are unique up to isomorphism.
  * Lambek's lemma: the structure map of a final coalgebra is an isomorphism.
  Instances proved elsewhere and not re-proved: streams (T59 core, unfold
  uniqueness) and hypersets (T105, unique decorations = finality of the
  powerset coalgebra); the dual (initial algebras) is the core's W (T59) and
  the NNO (T86).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Cat

namespace Found

namespace Coalg

universe u v

variable {C : ECat.{u, v}} (F : EFun C C)

structure Co where
  X : C.Ob
  str : C.Hom X (F.obj X)

def IsHom (A B : Co F) (h : C.Hom A.X B.X) : Prop :=
  C.heq (C.comp A.str (F.map h)) (C.comp h B.str)

theorem id_hom (A : Co F) : IsHom F A A (C.id A.X) :=
  C.htrans (C.rcong _ (F.map_id _)) (C.htrans (C.comp_id _) (C.hsymm (C.id_comp _)))

theorem comp_hom {A B D : Co F} {h : C.Hom A.X B.X} {k : C.Hom B.X D.X}
    (hh : IsHom F A B h) (hk : IsHom F B D k) : IsHom F A D (C.comp h k) :=
  C.htrans (C.rcong _ (F.map_comp h k))
  (C.htrans (C.hsymm (C.assoc _ _ _))
  (C.htrans (C.lcong hh _)
  (C.htrans (C.assoc _ _ _)
  (C.htrans (C.rcong h hk) (C.hsymm (C.assoc _ _ _))))))

structure Final where
  Z : Co F
  out : (A : Co F) → C.Hom A.X Z.X
  out_hom : ∀ A, IsHom F A Z (out A)
  uniq : ∀ A (h : C.Hom A.X Z.X), IsHom F A Z h → C.heq h (out A)

variable {F}

theorem endo_id (T : Final F) (h : C.Hom T.Z.X T.Z.X) (hh : IsHom F T.Z T.Z h) :
    C.heq h (C.id T.Z.X) :=
  C.htrans (T.uniq _ h hh) (C.hsymm (T.uniq _ _ (id_hom F T.Z)))

/-- final coalgebras are unique up to isomorphism -/
theorem final_iso (T S : Final F) :
    C.heq (C.comp (S.out T.Z) (T.out S.Z)) (C.id T.Z.X) :=
  endo_id T _ (comp_hom F (S.out_hom T.Z) (T.out_hom S.Z))

/-- Lambek's lemma: the structure map of a final coalgebra is invertible -/
theorem lambek (T : Final F) :
    C.heq (C.comp T.Z.str (T.out ⟨F.obj T.Z.X, F.map T.Z.str⟩)) (C.id T.Z.X) ∧
    C.heq (C.comp (T.out ⟨F.obj T.Z.X, F.map T.Z.str⟩) T.Z.str) (C.id (F.obj T.Z.X)) := by
  let A : Co F := ⟨F.obj T.Z.X, F.map T.Z.str⟩
  have hu : IsHom F A T.Z (T.out A) := T.out_hom A
  have hz : IsHom F T.Z A T.Z.str := C.hrefl _
  have h1 : C.heq (C.comp T.Z.str (T.out A)) (C.id T.Z.X) := endo_id T _ (comp_hom F hz hu)
  refine ⟨h1, ?_⟩
  exact C.htrans (C.hsymm hu)
    (C.htrans (C.hsymm (F.map_comp _ _)) (C.htrans (F.map_resp h1) (F.map_id _)))

end Coalg

end Found

#print axioms Found.Coalg.id_hom
#print axioms Found.Coalg.comp_hom
#print axioms Found.Coalg.endo_id
#print axioms Found.Coalg.final_iso
#print axioms Found.Coalg.lambek
