/-
  T201. found/Mereology — mereology as a point: a parthood preorder (free
  parameter) with overlap, supplementation and fusion.
  * General: overlap is reflexive on inhabited parts and symmetric.
  * Instance: inhabited predicates on any type with inclusion; strong
    supplementation (if every part of x overlaps y then x is part of y)
    holds constructively (singleton parts), and every family has a fusion
    (its union) — the line mereology ↔ Boolean algebras without ⊥ (cited).

  Lean 4 core only, hand-written proofs, no axioms.
-/

namespace Found

namespace Mereo

universe u

structure Parthood where
  E : Type u
  P : E → E → Prop
  refl : ∀ x, P x x
  trans : ∀ {x y z}, P x y → P y z → P x z

variable (M : Parthood.{u})

def Ov (x y : M.E) : Prop := ∃ z, M.P z x ∧ M.P z y

theorem ov_refl (x : M.E) : Ov M x x := ⟨x, M.refl x, M.refl x⟩
theorem ov_symm {x y : M.E} (h : Ov M x y) : Ov M y x := match h with | ⟨z, a, b⟩ => ⟨z, b, a⟩

/-! ## instance: inhabited predicates -/

variable (A : Type u)

def setsM : Parthood.{u} where
  E := {S : A → Prop // ∃ a, S a}
  P x y := ∀ a, x.val a → y.val a
  refl _ _ h := h
  trans h k a x := k a (h a x)

/-- strong supplementation holds for inhabited predicates -/
theorem strong_supp (x y : (setsM A).E) (h : ∀ z, (setsM A).P z x → Ov (setsM A) z y) :
    (setsM A).P x y := fun a ha =>
  match h ⟨fun b => b = a, a, rfl⟩ (fun _ e => e ▸ ha) with
  | ⟨w, hz1, hz2⟩ => match w.property with
    | ⟨b, hb⟩ => hz1 b hb ▸ hz2 b hb

/-- fusion: every inhabited family has a least upper bound (its union) -/
def fusion {I : Type u} (F : I → (setsM A).E) (i0 : I) : (setsM A).E :=
  ⟨fun a => ∃ i, (F i).val a, match (F i0).property with | ⟨a, h⟩ => ⟨a, i0, h⟩⟩

theorem fusion_ub {I : Type u} (F : I → (setsM A).E) (i0 : I) (i : I) : (setsM A).P (F i) (fusion A F i0) :=
  fun _ h => ⟨i, h⟩

theorem fusion_least {I : Type u} (F : I → (setsM A).E) (i0 : I) (y : (setsM A).E)
    (h : ∀ i, (setsM A).P (F i) y) : (setsM A).P (fusion A F i0) y :=
  fun a ⟨i, hi⟩ => h i a hi

end Mereo

end Found

#print axioms Found.Mereo.ov_symm
#print axioms Found.Mereo.strong_supp
#print axioms Found.Mereo.fusion_ub
#print axioms Found.Mereo.fusion_least
#print axioms Found.Mereo.ov_refl
