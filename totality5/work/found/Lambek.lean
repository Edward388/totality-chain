/-
  T112. found/Lambek — the Lambek calculus as a point: residuated monoids
  without exchange (two residuals \ and /), a free parameter.

  * Lambek algebra: preorder, associative ⊗, a ⊗ b ≤ c ⟺ b ≤ a \ c ⟺ a ≤ c / b.
  * Instance: languages over any alphabet (Prop-valued sets of words) with
    concatenation — the standard model; it is not commutative.
  * Line to linear logic (T68): with exchange (a⊗b ≤ b⊗a) the two residuals
    coincide up to ≤ both ways, which is the CRL case.

  Lean 4 core only, hand-written proofs, no axioms.
-/

namespace Found

namespace Lambek

universe u

structure LA where
  car : Type u
  le : car → car → Prop
  le_refl : ∀ a, le a a
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  tens : car → car → car
  under : car → car → car     -- a \ c
  over : car → car → car      -- c / b
  res_r : ∀ {a b c}, le (tens a b) c ↔ le b (under a c)
  res_l : ∀ {a b c}, le (tens a b) c ↔ le a (over c b)

/-- with exchange the two residuals agree -/
theorem exchange_residuals (L : LA.{u}) (exch : ∀ a b, L.le (L.tens a b) (L.tens b a)) (a c : L.car) :
    L.le (L.under a c) (L.over c a) ∧ L.le (L.over c a) (L.under a c) :=
  ⟨L.res_l.mp (L.le_trans (exch _ _) (L.res_r.mpr (L.le_refl _))),
   L.res_r.mp (L.le_trans (exch _ _) (L.res_l.mpr (L.le_refl _)))⟩

/-! ## languages -/

section Lang
variable (α : Type u)

def Lang : Type u := List α → Prop

def cat (L K : Lang α) : Lang α := fun w => ∃ x y, w = x ++ y ∧ L x ∧ K y
def under (L K : Lang α) : Lang α := fun y => ∀ x, L x → K (x ++ y)
def over (K L : Lang α) : Lang α := fun x => ∀ y, L y → K (x ++ y)
def sub (L K : Lang α) : Prop := ∀ w, L w → K w

def langLA : LA.{u} where
  car := Lang α
  le := sub α
  le_refl _ _ h := h
  le_trans h k w x := k w (h w x)
  tens := cat α
  under := under α
  over := over α
  res_r := ⟨fun h y m x l => h _ ⟨x, y, rfl, l, m⟩,
            fun h _ ⟨x, y, e, l, m⟩ => e ▸ h y m x l⟩
  res_l := ⟨fun h x l y m => h _ ⟨x, y, rfl, l, m⟩,
            fun h _ ⟨x, y, e, l, m⟩ => e ▸ h x l y m⟩

end Lang

def single {α : Type} (w : List α) : Lang α := fun v => v = w

/-- the language model is not commutative: {a}{b} ⊄ {b}{a} for a ≠ b -/
theorem not_commutative : ¬ sub Bool (cat Bool (single [true]) (single [false]))
    (cat Bool (single [false]) (single [true])) := by
  intro h
  match h [true, false] ⟨[true], [false], rfl, rfl, rfl⟩ with
  | ⟨x, y, e, hx, hy⟩ =>
    cases hx
    cases hy
    exact Bool.noConfusion (List.cons.inj e).1

end Lambek

end Found

#print axioms Found.Lambek.exchange_residuals
#print axioms Found.Lambek.langLA
#print axioms Found.Lambek.not_commutative
