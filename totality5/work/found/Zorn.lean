/-
  T106 (b), slice N3c(iv)(a). found/Zorn — Zorn's lemma in the classical
  point: if every chain of a partial order has an upper bound, there is a
  maximal element.  Proof: along the Zermelo well-order (found/Cardinal),
  x joins the greedy chain C when it lies strictly above every earlier member;
  an upper bound of C is maximal.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Cardinal

namespace Found

namespace ZL

open CP WO Card

variable (K : Classical') {P : Type} (le : P → P → Prop)
  (refl : ∀ x, le x x) (trans : ∀ {x y z}, le x y → le y z → le x z)
  (antisymm : ∀ {x y}, le x y → le y x → x = y)

def Lts (x y : P) : Prop := le x y ∧ x ≠ y

def Chain (C : P → Prop) : Prop := ∀ x y, C x → C y → le x y ∨ le y x

/-- the greedy chain -/
def InC : P → Prop :=
  (wf K P).fix (fun x rec => ∀ z (h : Lt' K z x), rec z h → Lts le z x)

theorem inC_eq (x : P) : InC K le x ↔ ∀ z, Lt' K z x → InC K le z → Lts le z x := by
  have e : InC K le x = ∀ z (h : Lt' K z x), InC K le z → Lts le z x := (wf K P).fix_eq _ x
  rw [e]

include refl in
theorem inC_chain : Chain le (InC K le) := fun x y hx hy => by
  rcases le_total K x y with hxy | hyx
  · rcases K.lem (x = y) with e | ne
    · rw [e]; exact Or.inl (refl y)
    · exact Or.inl ((inC_eq K le y).mp hy x ⟨hxy, fun hyx => ne (le_antisymm K x y hxy hyx)⟩ hx).1
  · rcases K.lem (y = x) with e | ne
    · rw [e]; exact Or.inl (refl x)
    · exact Or.inr ((inC_eq K le x).mp hx y ⟨hyx, fun hxy => ne (le_antisymm K y x hyx hxy)⟩ hy).1

include K refl trans antisymm in
/-- Zorn's lemma -/
theorem zorn (ub : ∀ C, Chain le C → ∃ u, ∀ x, C x → le x u) : ∃ m, ∀ y, le m y → y = m :=
  match ub (InC K le) (inC_chain K le refl) with
  | ⟨u, hu⟩ => ⟨u, fun y huy => dne K _ (fun hne => by
      -- y is strictly above every member of the chain, so it joins it, so y ≤ u
      have hy : InC K le y := (inC_eq K le y).mpr (fun z _ hz =>
        ⟨trans (hu z hz) huy, fun e => hne (antisymm (e ▸ hu z hz) huy)⟩)
      exact hne (antisymm (hu y hy) huy))⟩

/-! ## the preorder version (no antisymmetry needed) -/

section Pre
variable {Q : Type} (pl : Q → Q → Prop) (prefl : ∀ x, pl x x) (ptrans : ∀ {x y z}, pl x y → pl y z → pl x z)

def SLt (x y : Q) : Prop := pl x y ∧ ¬ pl y x

def InCp : Q → Prop :=
  (wf K Q).fix (fun x rec => ∀ z (h : Lt' K z x), rec z h → SLt pl z x)

theorem inCp_eq (x : Q) : InCp K pl x ↔ ∀ z, Lt' K z x → InCp K pl z → SLt pl z x := by
  have e : InCp K pl x = ∀ z (h : Lt' K z x), InCp K pl z → SLt pl z x := (wf K Q).fix_eq _ x
  rw [e]

include prefl in
theorem inCp_chain : Chain pl (InCp K pl) := fun x y hx hy => by
  rcases le_total K x y with hxy | hyx
  · rcases K.lem (x = y) with e | ne
    · rw [e]; exact Or.inl (prefl y)
    · exact Or.inl ((inCp_eq K pl y).mp hy x ⟨hxy, fun hyx => ne (le_antisymm K x y hxy hyx)⟩ hx).1
  · rcases K.lem (y = x) with e | ne
    · rw [e]; exact Or.inl (prefl x)
    · exact Or.inr ((inCp_eq K pl x).mp hx y ⟨hyx, fun hxy => ne (le_antisymm K y x hyx hxy)⟩ hy).1

include K prefl ptrans in
/-- Zorn's lemma for preorders: a maximal element up to equivalence -/
theorem zorn_pre (ub : ∀ C, Chain pl C → ∃ u, ∀ x, C x → pl x u) : ∃ m, ∀ y, pl m y → pl y m :=
  match ub (InCp K pl) (inCp_chain K pl prefl) with
  | ⟨u, hu⟩ => ⟨u, fun y huy => dne K _ (fun hn => by
      have hy : InCp K pl y := (inCp_eq K pl y).mpr (fun z _ hz =>
        ⟨ptrans (hu z hz) huy, fun hyz => hn (ptrans hyz (hu z hz))⟩)
      exact hn (hu y hy))⟩

end Pre

end ZL

end Found

#print axioms Found.ZL.inC_chain
#print axioms Found.ZL.zorn
#print axioms Found.ZL.zorn_pre
#print axioms Found.ZL.inC_eq
#print axioms Found.ZL.inCp_eq
#print axioms Found.ZL.inCp_chain
