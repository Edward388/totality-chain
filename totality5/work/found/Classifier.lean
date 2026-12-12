/-
  T97. found/Classifier — subobject classifiers in the setoid stem, in
  general: any two are isomorphic (core's Iso', T59).

  A classifier is a setoid Ω with a point t such that every ≈-respecting
  predicate φ on any setoid X has a characteristic map χ : X → Ω with
  φ x ⟺ χ x ≈ t, unique up to pointwise ≈.
  * The core's OmegaU (ULift Prop, ↔) with t = True is one (T59 chiU).
  * Any two classifiers are isomorphic.
  The Heyting structure on Ω (T63), Lawvere–Tierney topologies as nuclei
  (T108) and sheaf truth values (T95) are reused, not re-proved;
  sheafification stays OPEN (L95a).

  Lean 4 core only, hand-written proofs, no axioms.
  CIC dependence: OmegaU = ULift Prop.
-/
import found.Core

namespace Found

namespace Classif

open Core

universe u

structure Classifier where
  Om : Setd.{u}
  t : Om.car
  chi : {X : Setd.{u}} → (φ : X.car → Prop) → RespP X φ → SHom X Om
  spec : ∀ {X : Setd.{u}} (φ : X.car → Prop) (h : RespP X φ) (x : X.car), φ x ↔ Om.eqv ((chi φ h).fn x) t
  uniq : ∀ {X : Setd.{u}} (φ : X.car → Prop) (h : RespP X φ) (g : SHom X Om),
    (∀ x, φ x ↔ Om.eqv (g.fn x) t) → ∀ x, Om.eqv (g.fn x) ((chi φ h).fn x)

/-- the core's Ω is a classifier -/
def coreOmega : Classifier.{u} where
  Om := OmegaU
  t := ⟨True⟩
  chi φ h := chiU φ h
  spec _ _ _ := ⟨fun p => ⟨fun _ => trivial, fun _ => p⟩, fun e => e.mpr trivial⟩
  uniq _ _ _ hg x := ⟨fun p => (hg x).mpr ⟨fun _ => trivial, fun _ => p⟩,
                     fun p => ((hg x).mp p).mpr trivial⟩

def isT (A : Classifier.{u}) : A.Om.car → Prop := fun y => A.Om.eqv y A.t

theorem isT_resp (A : Classifier.{u}) : RespP A.Om (isT A) :=
  fun e h => A.Om.trans (A.Om.symm e) h

/-- any two classifiers are isomorphic -/
theorem unique (A B : Classifier.{u}) : Iso' A.Om B.Om := by
  let f := B.chi (isT A) (isT_resp A)
  let g := A.chi (isT B) (isT_resp B)
  refine ⟨f, g, ?_, ?_⟩
  · intro y
    have key : ∀ z, isT A z ↔ A.Om.eqv ((SetdCat.comp f g).fn z) A.t := fun z =>
      ((B.spec (isT A) (isT_resp A) z).trans (A.spec (isT B) (isT_resp B) _))
    have k1 := A.uniq (isT A) (isT_resp A) (SetdCat.comp f g) key y
    have k2 := A.uniq (isT A) (isT_resp A) (SetdCat.id A.Om) (fun _ => Iff.rfl) y
    exact A.Om.trans k1 (A.Om.symm k2)
  · intro y
    have key : ∀ z, isT B z ↔ B.Om.eqv ((SetdCat.comp g f).fn z) B.t := fun z =>
      ((A.spec (isT B) (isT_resp B) z).trans (B.spec (isT A) (isT_resp A) _))
    have k1 := B.uniq (isT B) (isT_resp B) (SetdCat.comp g f) key y
    have k2 := B.uniq (isT B) (isT_resp B) (SetdCat.id B.Om) (fun _ => Iff.rfl) y
    exact B.Om.trans k1 (B.Om.symm k2)

end Classif

end Found

#print axioms Found.Classif.coreOmega
#print axioms Found.Classif.isT_resp
#print axioms Found.Classif.unique
