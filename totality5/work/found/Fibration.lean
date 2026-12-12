/-
  T151. found/Fibration — Lawvere's hyperdoctrines as a structure on the
  category parameter C: for each object a Heyting algebra of "predicates",
  reindexing along maps, and left/right adjoints ∃_f ⊣ f* ⊣ ∀_f.
  (Fibrations in general are the Grothendieck construction of such indexed
  data — cited; here the indexed form.)
  * Instance: the setoid stem with respecting predicates (T63 SubHA) and
    T73's ∃/∀ (no re-proofs).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.HigherOrder

namespace Found

namespace Hyper

universe u v w

structure Hyperdoctrine (C : ECat.{u, v}) where
  P : C.Ob → HA.{w}
  pull : {a b : C.Ob} → C.Hom a b → (P b).car → (P a).car
  ex : {a b : C.Ob} → C.Hom a b → (P a).car → (P b).car
  all : {a b : C.Ob} → C.Hom a b → (P a).car → (P b).car
  ex_adj : ∀ {a b} (f : C.Hom a b) (φ : (P a).car) (ψ : (P b).car),
    (P b).le (ex f φ) ψ ↔ (P a).le φ (pull f ψ)
  all_adj : ∀ {a b} (f : C.Hom a b) (ψ : (P b).car) (φ : (P a).car),
    (P a).le (pull f ψ) φ ↔ (P b).le ψ (all f φ)

/-- the setoid hyperdoctrine -/
def setoidHD : Hyperdoctrine SetdCat.{0} where
  P X := SubHA X
  pull f ψ := HO.pull f ψ
  ex f φ := HO.exF f φ
  all f φ := HO.allF f φ
  ex_adj f φ ψ := HO.ex_adj f φ ψ
  all_adj f ψ φ := HO.all_adj f ψ φ

/-- in any hyperdoctrine, ∃_f is monotone (from the adjunction alone) -/
theorem ex_mono {C : ECat.{u, v}} (H : Hyperdoctrine.{u, v, w} C) {a b : C.Ob} (f : C.Hom a b)
    {φ φ' : (H.P a).car} (h : (H.P a).le φ φ') : (H.P b).le (H.ex f φ) (H.ex f φ') :=
  (H.ex_adj f φ _).mpr ((H.P a).le_trans h ((H.ex_adj f φ' _).mp ((H.P b).le_refl _)))

/-- and ∀_f is monotone -/
theorem all_mono {C : ECat.{u, v}} (H : Hyperdoctrine.{u, v, w} C) {a b : C.Ob} (f : C.Hom a b)
    {φ φ' : (H.P a).car} (h : (H.P a).le φ φ') : (H.P b).le (H.all f φ) (H.all f φ') :=
  (H.all_adj f _ φ').mp ((H.P a).le_trans ((H.all_adj f _ φ).mpr ((H.P b).le_refl _)) h)

end Hyper

end Found

#print axioms Found.Hyper.setoidHD
#print axioms Found.Hyper.ex_mono
#print axioms Found.Hyper.all_mono
