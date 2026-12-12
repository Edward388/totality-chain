/-
  T87. found/Setoid — the setoid model as the frame's set theory.

  * Quotients without Quot.sound: the quotient of a setoid by a coarser
    equivalence is the same carrier with the new relation; it has the
    universal property of the quotient (maps respecting R factor uniquely).
  * Function extensionality holds in the setoid exponential by construction
    (equality of maps is pointwise), unlike for plain types (T62).
  * Choice as a condition: the axiom of choice for setoids (every surjection
    has a section) implies excluded middle (Diaconescu–Goodman–Myhill), so
    choice is exactly what separates the setoid model from a Boolean one.
  * Type-theoretic choice (Σ form) holds outright.

  Lean 4 core only, hand-written proofs, no axioms.

  CIC dependence: Σ-choice without large elimination of Subtype; Diaconescu only through Bool decidability.
-/
import found.CCC

namespace Found

namespace SetoidModel

/-! ## Quotients as setoids -/

structure Coarser (X : Setd.{0}) where
  R : X.car → X.car → Prop
  refl : ∀ a, R a a
  symm : ∀ {a b}, R a b → R b a
  trans : ∀ {a b c}, R a b → R b c → R a c
  coarser : ∀ {a b}, X.eqv a b → R a b

def quot {X : Setd.{0}} (C : Coarser X) : Setd.{0} := ⟨X.car, C.R, C.refl, C.symm, C.trans⟩

def proj {X : Setd.{0}} (C : Coarser X) : SHom X (quot C) := ⟨fun x => x, fun h => C.coarser h⟩

/-- the projection identifies exactly the R-related elements -/
theorem proj_eqv {X : Setd.{0}} (C : Coarser X) (a b : X.car) :
    (quot C).eqv ((proj C).fn a) ((proj C).fn b) ↔ C.R a b := Iff.rfl

/-- universal property: a map respecting R factors through the quotient -/
def lift {X Y : Setd.{0}} (C : Coarser X) (f : SHom X Y) (hf : ∀ {a b}, C.R a b → Y.eqv (f.fn a) (f.fn b)) :
    SHom (quot C) Y := ⟨f.fn, hf⟩

theorem lift_comm {X Y : Setd.{0}} (C : Coarser X) (f : SHom X Y)
    (hf : ∀ {a b}, C.R a b → Y.eqv (f.fn a) (f.fn b)) :
    SetdCat.heq (SetdCat.comp (proj C) (lift C f hf)) f := fun x => Y.refl (f.fn x)

theorem lift_unique {X Y : Setd.{0}} (C : Coarser X) (f : SHom X Y)
    (hf : ∀ {a b}, C.R a b → Y.eqv (f.fn a) (f.fn b)) (g : SHom (quot C) Y)
    (hg : SetdCat.heq (SetdCat.comp (proj C) g) f) : SetdCat.heq g (lift C f hf) := hg

/-! ## Function extensionality in the setoid model -/

theorem setoid_funext {X Y : Setd.{0}} (f g : SHom X Y) (h : ∀ x, Y.eqv (f.fn x) (g.fn x)) :
    (expS X Y).eqv f g := h

/-! ## Choice ⇒ excluded middle -/

def Surj {X Y : Setd.{0}} (f : SHom X Y) : Prop := ∀ y, ∃ x, Y.eqv (f.fn x) y

def SetoidAC : Prop :=
  ∀ (X Y : Setd.{0}) (f : SHom X Y), Surj f → ∃ s : SHom Y X, ∀ y, Y.eqv (f.fn (s.fn y)) y

def boolEq : Setd.{0} := ⟨Bool, Eq, fun _ => rfl, fun h => h.symm, fun h k => h.trans k⟩

def boolP (P : Prop) : Setd.{0} where
  car := Bool
  eqv a b := a = b ∨ P
  refl _ := Or.inl rfl
  symm h := h.elim (fun e => Or.inl e.symm) Or.inr
  trans h k := h.elim (fun e => k.elim (fun e' => Or.inl (e.trans e')) Or.inr) Or.inr

/-- Diaconescu–Goodman–Myhill in the setoid model -/
theorem ac_lem (hAC : SetoidAC) (P : Prop) : P ∨ ¬ P :=
  match hAC boolEq (boolP P) ⟨fun b => b, fun e => Or.inl e⟩ (fun y => ⟨y, Or.inl rfl⟩) with
  | ⟨s, hs⟩ =>
    match hs true, hs false with
    | Or.inr p, _ => Or.inl p
    | _, Or.inr p => Or.inl p
    | Or.inl e1, Or.inl e2 =>
      Or.inr fun p =>
        have k : s.fn true = s.fn false := s.resp (Or.inr p)
        Bool.noConfusion (e1.symm.trans (k.trans e2))

/-- type-theoretic choice (Σ form) holds outright -/
theorem sigma_choice {A B : Type} (R : A → B → Prop) (h : ∀ a, {b // R a b}) :
    ∃ f : A → B, ∀ a, R a (f a) := ⟨fun a => (h a).val, fun a => (h a).property⟩

end SetoidModel

end Found

#print axioms Found.SetoidModel.proj_eqv
#print axioms Found.SetoidModel.lift
#print axioms Found.SetoidModel.lift_comm
#print axioms Found.SetoidModel.lift_unique
#print axioms Found.SetoidModel.setoid_funext
#print axioms Found.SetoidModel.ac_lem
#print axioms Found.SetoidModel.sigma_choice
