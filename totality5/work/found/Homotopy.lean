/-
  T135. found/Homotopy — homotopy theory as a point: the homotopy category
  is a localization; on objects it is the core's localization (T59, op 7)
  of the object setoid at "connected by a weak equivalence".
  * π₀ / Ho on objects: Loc(Ob, W) with the universal property (maps of
    objects inverting W factor uniquely).
  * For the trivial model structure (T133) W-related objects are
    isomorphic, so Ho = C on objects.
  The full Ho(C) on morphisms (zig-zags) and Quillen equivalences are the
  known continuation (cited).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.ModelCat
import found.Core

namespace Found

namespace Htpy

open Core

universe u v

variable {C : ECat.{u, v}} (M : Model.ModelStr C)

/-- objects as a discrete setoid -/
def obS (C : ECat.{u, v}) : Setd.{u} := ⟨C.Ob, Eq, fun _ => rfl, fun h => h.symm, fun h k => h.trans k⟩

def WRel (a b : C.Ob) : Prop := ∃ f : C.Hom a b, M.W f

/-- π₀ = objects localized at weak equivalences -/
def pi0 : Setd.{u} := loc (obS C) (WRel M)

theorem we_identified {a b : C.Ob} (f : C.Hom a b) (hf : M.W f) :
    (pi0 M).eqv ((locMap (obS C) (WRel M)).fn a) ((locMap (obS C) (WRel M)).fn b) :=
  loc_inverts (X := obS C) (WRel M) ⟨f, hf⟩

/-- universal property: an invariant of objects that is constant along weak
  equivalences factors through π₀ -/
def factor {Y : Setd.{u}} (F : SHom (obS C) Y) (hF : ∀ {a b}, WRel M a b → Y.eqv (F.fn a) (F.fn b)) :
    SHom (pi0 M) Y := locLift (X := obS C) (WRel M) F hF

theorem factor_comm {Y : Setd.{u}} (F : SHom (obS C) Y) (hF : ∀ {a b}, WRel M a b → Y.eqv (F.fn a) (F.fn b)) :
    SetdCat.heq (SetdCat.comp (locMap (obS C) (WRel M)) (factor M F hF)) F :=
  locLift_comm (X := obS C) (WRel M) F hF

/-- in the trivial model structure, π₀-identified objects are isomorphic -/
theorem trivial_iso {a b : (obS C).car} (h : Gen (obS C) (WRel (Model.trivialModel C)) a b) :
    ∃ f : C.Hom a b, Model.IsIso f := by
  induction h with
  | base e => cases e; exact ⟨C.id _, Model.iso_id _⟩
  | rel r => exact r
  | symm _ ih => exact match ih with
    | ⟨f, ⟨g, h1, h2⟩⟩ => ⟨g, ⟨f, h2, h1⟩⟩
  | trans _ _ ih₁ ih₂ => exact match ih₁, ih₂ with
    | ⟨f, hf⟩, ⟨g, hg⟩ => ⟨C.comp f g, Model.iso_comp hf hg⟩

end Htpy

end Found

#print axioms Found.Htpy.we_identified
#print axioms Found.Htpy.factor_comm
#print axioms Found.Htpy.trivial_iso
