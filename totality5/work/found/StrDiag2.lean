/-
  T193, string diagrams, part 2. found/StrDiag2 — the combinatorial
  Joyal–Street theorem, completeness half and the equivalence:
  * reading a diagram back as a term (each layer = id ⊗ box ⊗ id, layers
    composed); every term is equal to the reading of its diagram;
  * an interchange move does not change the reading (up to ≈), and keeps
    the typing;
  * theorem (joyal_street): two terms of the same type are equal in the
    free strict monoidal category iff their string diagrams are related by
    interchange moves — string diagrams modulo deformation (in its
    combinatorial form) are the free strict monoidal category.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.StrDiag1

namespace Found

namespace SD

variable {S : Sig}

def wh (l : Ly S) : Tm S := .tens (.tens (.id l.L) (.gen l.g)) (.id l.R)

def read (A : Ob) : List (Ly S) → Tm S
  | [] => .id A
  | l :: D => .comp (wh l) (read (l.L ++ S.cod l.g ++ l.R) D)

theorem ty_wh (L R : Ob) (g : S.G) : Ty (wh ⟨L, g, R⟩) (L ++ S.dom g ++ R) (L ++ S.cod g ++ R) :=
  .tens (.tens (.id L) (.gen g)) (.id R)

theorem read_ty : {D : List (Ly S)} → {A B : Ob} → DTy D A B → Ty (read A D) A B
  | _, _, _, .nil A => .id A
  | _, _, _, @DTy.cons _ L R g _ _ _ e h => by
    subst e
    exact .comp (ty_wh L R g) (read_ty h)

theorem E_trans {t u v : Tm S} (h1 : Eqv t u) (h2 : Eqv u v) : Eqv t v := .trans h1 h2

/-! ## reading and the operations on diagrams -/

theorem read_app : {D : List (Ly S)} → {A B : Ob} → DTy D A B → {E : List (Ly S)} → {C : Ob} → DTy E B C →
    Eqv (read A (D ++ E)) (.comp (read A D) (read B E))
  | _, _, _, .nil _, _, _, hE => .symm (.idL (read_ty hE))
  | _, _, _, @DTy.cons _ L R g _ _ _ _ h, _, _, hE =>
    E_trans (.compC (.refl _) (read_app h hE)) (.symm (.assoc _ _ _))

theorem read_wR (C : Ob) : {D : List (Ly S)} → {A B : Ob} → DTy D A B →
    Eqv (read (A ++ C) (wR C D)) (.tens (read A D) (.id C))
  | _, _, _, .nil A => .symm (.tid A C)
  | _, _, _, @DTy.cons _ L R g D _ _ e h => by
    subst e
    have ih := read_wR C h
    rw [app_assoc (L ++ S.cod g) R C] at ih
    show Eqv (.comp (wh ⟨L, g, R ++ C⟩) (read (L ++ S.cod g ++ (R ++ C)) (wR C D))) _
    have hw : Eqv (wh (⟨L, g, R ++ C⟩ : Ly S)) (.tens (wh ⟨L, g, R⟩) (.id C)) :=
      E_trans (.tensC (.refl _) (.symm (.tid R C))) (.symm (.tassoc _ _ _))
    exact E_trans (.compC hw ih) (E_trans (.inter (ty_wh L R g) (read_ty h) (.id C) (.id C))
      (.tensC (.refl _) (.idL (.id C))))

theorem read_wL (C : Ob) : {D : List (Ly S)} → {A B : Ob} → DTy D A B →
    Eqv (read (C ++ A) (wL C D)) (.tens (.id C) (read A D))
  | _, _, _, .nil A => .symm (.tid C A)
  | _, _, _, @DTy.cons _ L R g D _ _ e h => by
    subst e
    have ih := read_wL C h
    rw [eqL C L (S.cod g) R] at ih
    show Eqv (.comp (wh ⟨C ++ L, g, R⟩) (read ((C ++ L) ++ S.cod g ++ R) (wL C D))) _
    have hw : Eqv (wh (⟨C ++ L, g, R⟩ : Ly S)) (.tens (.id C) (wh ⟨L, g, R⟩)) :=
      E_trans (.tensC (.tensC (.symm (.tid C L)) (.refl _)) (.refl _))
        (E_trans (.tensC (.tassoc _ _ _) (.refl _)) (.tassoc _ _ _))
    exact E_trans (.compC hw ih) (E_trans (.inter (.id C) (.id C) (ty_wh L R g) (read_ty h))
      (.tensC (.idL (.id C)) (.refl _)))

/-- every term equals the reading of its diagram -/
theorem term_read {t : Tm S} {A B : Ob} (h : Ty t A B) : Eqv t (read A (diag t)) := by
  induction h with
  | id A => exact .refl _
  | gen g =>
    show Eqv (.gen g) (.comp (wh ⟨[], g, []⟩) (.id ([] ++ S.cod g ++ [])))
    exact .symm (E_trans (.idR (ty_wh [] [] g)) (E_trans (.tunitR _) (.tunitL _)))
  | comp hf hg ih1 ih2 =>
    exact E_trans (.compC ih1 ih2) (.symm (read_app (diag_ty hf) (diag_ty hg)))
  | @tens f g A B C D hf hg ih1 ih2 =>
    show Eqv _ (read (A ++ C) (wR (dom g) (diag f) ++ wL (cod f) (diag g)))
    rw [(ty_dc hg).1, (ty_dc hf).2]
    have a1 := read_app (diag_ty.dty_wR C (diag_ty hf)) (diag_ty.dty_wL B (diag_ty hg))
    have a2 : Eqv (Tm.comp (read (A ++ C) (wR C (diag f))) (read (B ++ C) (wL B (diag g))))
        (.tens (read A (diag f)) (read C (diag g))) :=
      E_trans (.compC (read_wR C (diag_ty hf)) (read_wL B (diag_ty hg)))
        (E_trans (.inter (read_ty (diag_ty hf)) (.id B) (.id C) (read_ty (diag_ty hg)))
          (.tensC (.idR (read_ty (diag_ty hf))) (.idL (read_ty (diag_ty hg)))))
    exact E_trans (.tensC ih1 ih2) (.symm (E_trans a1 a2))

/-! ## interchange moves -/

theorem k1 (X d M e Y : Ob) : X ++ d ++ (M ++ e ++ Y) = X ++ d ++ M ++ e ++ Y := by
  rw [app_assoc M e Y, app_assoc (X ++ d ++ M) e Y, app_assoc (X ++ d) M, app_assoc X d]

/-- the interchange of two boxes side by side, on terms -/
theorem swap_eqv (X M Y : Ob) (g1 g2 : S.G) :
    Eqv (Tm.comp (wh ⟨X, g1, M ++ S.dom g2 ++ Y⟩) (wh ⟨X ++ S.cod g1 ++ M, g2, Y⟩))
      (.comp (wh ⟨X ++ S.dom g1 ++ M, g2, Y⟩) (wh ⟨X, g1, M ++ S.cod g2 ++ Y⟩)) :=
  let P : Tm S := .tens (.id X) (.gen g1)
  let Q : Tm S := .tens (.tens (.id M) (.gen g2)) (.id Y)
  have hP : Ty P (X ++ S.dom g1) (X ++ S.cod g1) := .tens (.id X) (.gen g1)
  have hQ : Ty Q (M ++ S.dom g2 ++ Y) (M ++ S.cod g2 ++ Y) := ty_wh M Y g2
  have side : ∀ Z : Ob, Eqv (wh (⟨Z ++ M, g2, Y⟩ : Ly S)) (.tens (.id Z) Q) := fun Z =>
    E_trans (.tensC (.tensC (.symm (.tid Z M)) (.refl _)) (.refl _))
      (E_trans (.tensC (.tassoc _ _ _) (.refl _)) (.tassoc _ _ _))
  have l1 : Eqv (Tm.comp (wh ⟨X, g1, M ++ S.dom g2 ++ Y⟩) (wh ⟨X ++ S.cod g1 ++ M, g2, Y⟩)) (.tens P Q) :=
    E_trans (.compC (.refl _) (side (X ++ S.cod g1)))
      (E_trans (.inter hP (.id _) (.id _) hQ) (.tensC (.idR hP) (.idL hQ)))
  have l2 : Eqv (Tm.comp (wh ⟨X ++ S.dom g1 ++ M, g2, Y⟩) (wh ⟨X, g1, M ++ S.cod g2 ++ Y⟩)) (.tens P Q) :=
    E_trans (.compC (side (X ++ S.dom g1)) (.refl _))
      (E_trans (.inter (.id _) hP hQ (.id _)) (.tensC (.idL hP) (.idR hQ)))
  E_trans l1 (.symm l2)

/-- an interchange move keeps the typing and the reading -/
theorem istep_read {D D' : List (Ly S)} (s : IStep D D') :
    ∀ {A B : Ob}, (DTy D A B ↔ DTy D' A B) ∧ (DTy D A B → Eqv (read A D) (read A D')) := by
  induction s with
  | @here X M Y R1 L2 L2' R1' g1 g2 Q e1 e2 e3 e4 =>
    subst e1; subst e2; subst e3; subst e4
    intro A B
    have mid : X ++ S.cod g1 ++ M ++ S.cod g2 ++ Y = X ++ S.cod g1 ++ (M ++ S.cod g2 ++ Y) :=
      (k1 X (S.cod g1) M (S.cod g2) Y).symm
    refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
    · match h with
      | .cons ea (.cons _ hq) =>
        exact .cons (ea.trans (k1 X _ M _ Y)) (.cons (k1 X (S.dom g1) M (S.cod g2) Y).symm (by rw [← mid]; exact hq))
    · match h with
      | .cons ea (.cons _ hq) =>
        refine .cons (ea.trans (k1 X _ M _ Y).symm) (.cons (k1 X (S.cod g1) M (S.dom g2) Y) ?_)
        rw [mid]
        exact hq
    · show Eqv (.comp (wh ⟨X, g1, M ++ S.dom g2 ++ Y⟩) (.comp (wh ⟨X ++ S.cod g1 ++ M, g2, Y⟩)
          (read (X ++ S.cod g1 ++ M ++ S.cod g2 ++ Y) Q)))
        (.comp (wh ⟨X ++ S.dom g1 ++ M, g2, Y⟩) (.comp (wh ⟨X, g1, M ++ S.cod g2 ++ Y⟩)
          (read (X ++ S.cod g1 ++ (M ++ S.cod g2 ++ Y)) Q)))
      rw [← mid]
      exact E_trans (.symm (.assoc _ _ _)) (E_trans (.compC (swap_eqv X M Y g1 g2) (.refl _)) (.assoc _ _ _))
  | cons l _ ih =>
    intro A B
    refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
    · match h with
      | .cons e hq => exact .cons e ((ih).1.1 hq)
    · match h with
      | .cons e hq => exact .cons e ((ih).1.2 hq)
    · match h with
      | .cons _ hq => exact .compC (.refl _) ((ih).2 hq)

theorem deq_read {D D' : List (Ly S)} (h : DEq D D') :
    ∀ {A B : Ob}, (DTy D A B ↔ DTy D' A B) ∧ (DTy D A B → Eqv (read A D) (read A D')) := by
  induction h with
  | refl => exact fun {_ _} => ⟨Iff.rfl, fun _ => .refl _⟩
  | step s => exact istep_read s
  | symm _ ih => exact fun {_ _} => ⟨ih.1.symm, fun h => .symm (ih.2 (ih.1.2 h))⟩
  | trans _ _ ih1 ih2 => exact fun {_ _} => ⟨ih1.1.trans ih2.1, fun h => E_trans (ih1.2 h) (ih2.2 (ih1.1.1 h))⟩

/-- the combinatorial Joyal–Street theorem: string diagrams modulo interchange
  are the free strict monoidal category -/
theorem joyal_street {t u : Tm S} {A B : Ob} (ht : Ty t A B) (hu : Ty u A B) :
    Eqv t u ↔ DEq (diag t) (diag u) :=
  ⟨sound, fun h => E_trans (term_read ht) (E_trans ((deq_read h).2 (diag_ty ht)) (.symm (term_read hu)))⟩

end SD

end Found

#print axioms Found.SD.read_ty
#print axioms Found.SD.read_app
#print axioms Found.SD.read_wR
#print axioms Found.SD.read_wL
#print axioms Found.SD.term_read
#print axioms Found.SD.k1
#print axioms Found.SD.swap_eqv
#print axioms Found.SD.istep_read
#print axioms Found.SD.deq_read
#print axioms Found.SD.joyal_street
#print axioms Found.SD.ty_wh
#print axioms Found.SD.E_trans
