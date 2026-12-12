/-
  T194, classifying locales. found/Classifying — a propositional geometric
  theory T (sequents φ ⊢ ψ of geometric formulas, found/GeometricLogic)
  has a classifying locale, presented by its syntax:
  * geometric derivability ⊢_T (order, ⊤, ∧, ⋁, frame distributivity, the
    axioms of T);
  * soundness: in every frame, an interpretation of the atoms satisfying
    the axioms satisfies every derivable sequent (a model of T);
  * universal property: models of T in a frame L correspond to the maps
    from the syntactic frame to L preserving ⊢_T, ⊤, ∧ and ⋁ (geometric
    morphisms into the classifying locale): every model v gives such a map
    (interp v), every such map h is (up to ≤ both ways) interp of the model
    h ∘ atom, and the round trip on models is the identity.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.GeometricLogic

namespace Found

namespace Cls

open Loc Geo

universe u

/-- a propositional geometric theory: a set of sequents -/
abbrev Theory : Type (u + 1) := GF.{u} → GF.{u} → Prop

/-- geometric derivability from T -/
inductive GD (T : Theory.{u}) : GF.{u} → GF.{u} → Prop where
  | refl (a) : GD T a a
  | trans {a b c} : GD T a b → GD T b c → GD T a c
  | top (a) : GD T a .top
  | andL (a b) : GD T (.and a b) a
  | andR (a b) : GD T (.and a b) b
  | andI {a b c} : GD T c a → GD T c b → GD T c (.and a b)
  | supI {I : Type u} (f : I → GF.{u}) (i : I) : GD T (f i) (.sup f)
  | supE {I : Type u} (f : I → GF.{u}) (c) : (∀ i, GD T (f i) c) → GD T (.sup f) c
  | dist {I : Type u} (a) (f : I → GF.{u}) : GD T (.and a (.sup f)) (.sup (fun i => .and a (f i)))
  | ax {a b} : T a b → GD T a b

/-- a model of T in a frame -/
def Model (T : Theory.{u}) (L : Frame.{u}) (v : Nat → L.car) : Prop :=
  ∀ a b, T a b → L.le (interp L v a) (interp L v b)

/-- soundness -/
theorem sound (T : Theory.{u}) (L : Frame.{u}) (v : Nat → L.car) (hv : Model T L v) {a b : GF.{u}}
    (d : GD T a b) : L.le (interp L v a) (interp L v b) := by
  induction d with
  | refl => exact L.le_refl _
  | trans _ _ ih1 ih2 => exact L.le_trans ih1 ih2
  | top => exact L.le_top _
  | andL => exact L.meet_l _ _
  | andR => exact L.meet_r _ _
  | andI _ _ ih1 ih2 => exact L.meet_univ ih1 ih2
  | supI f i => exact L.sup_ub (fun i => interp L v (f i)) i
  | supE f c _ ih => exact L.sup_least _ _ ih
  | dist a f => exact L.distrib _ _
  | ax h => exact hv _ _ h

/-- maps out of the syntactic frame preserving the structure (geometric morphisms into it) -/
structure SHom (T : Theory.{u}) (L : Frame.{u}) where
  h : GF.{u} → L.car
  mono : ∀ {a b}, GD T a b → L.le (h a) (h b)
  top : L.le L.top (h .top)
  meet : ∀ a b, L.le (L.meet (h a) (h b)) (h (.and a b))
  sup : ∀ {I : Type u} (f : I → GF.{u}), L.le (h (.sup f)) (L.sup (fun i => h (f i)))

/-- a model gives a structure-preserving map -/
def ofModel (T : Theory.{u}) (L : Frame.{u}) (v : Nat → L.car) (hv : Model T L v) : SHom T L where
  h := interp L v
  mono := sound T L v hv
  top := L.le_refl _
  meet _ _ := L.le_refl _
  sup _ := L.le_refl _

/-- a structure-preserving map gives a model -/
theorem toModel (T : Theory.{u}) (L : Frame.{u}) (φ : SHom T L) : Model T L (fun n => φ.h (.atom n)) :=
  fun a b hab => match unique T L φ a, unique T L φ b with
  | ⟨_, ha⟩, ⟨hb, _⟩ => L.le_trans ha (L.le_trans (φ.mono (.ax hab)) hb)
where
  /-- every structure-preserving map is interp of its atoms -/
  unique (T : Theory.{u}) (L : Frame.{u}) (φ : SHom T L) : (g : GF.{u}) →
      L.le (φ.h g) (interp L (fun n => φ.h (.atom n)) g) ∧ L.le (interp L (fun n => φ.h (.atom n)) g) (φ.h g)
    | .atom _ => ⟨L.le_refl _, L.le_refl _⟩
    | .top => ⟨L.le_top _, φ.top⟩
    | .and a b =>
      ⟨L.meet_univ (L.le_trans (φ.mono (.andL a b)) (unique T L φ a).1)
          (L.le_trans (φ.mono (.andR a b)) (unique T L φ b).1),
       L.le_trans (L.meet_univ (L.le_trans (L.meet_l _ _) (unique T L φ a).2)
          (L.le_trans (L.meet_r _ _) (unique T L φ b).2)) (φ.meet a b)⟩
    | .sup f =>
      ⟨L.le_trans (φ.sup f) (L.sup_least _ _ (fun i =>
          L.le_trans (unique T L φ (f i)).1 (L.sup_ub (fun i => interp L (fun n => φ.h (.atom n)) (f i)) i))),
       L.sup_least _ _ (fun i => L.le_trans (unique T L φ (f i)).2 (φ.mono (.supI f i)))⟩

/-- the universal property: the map of the model of a map is the map (both inequalities) -/
theorem classify (T : Theory.{u}) (L : Frame.{u}) (φ : SHom T L) (g : GF.{u}) :
    L.le (φ.h g) ((ofModel T L _ (toModel T L φ)).h g) ∧ L.le ((ofModel T L _ (toModel T L φ)).h g) (φ.h g) :=
  toModel.unique T L φ g

/-- and the model of the map of a model is the model (on atoms, definitionally) -/
theorem classify_model (T : Theory.{u}) (L : Frame.{u}) (v : Nat → L.car) (hv : Model T L v) (n : Nat) :
    (ofModel T L v hv).h (.atom n) = v n := rfl

end Cls

end Found

#print axioms Found.Cls.sound
#print axioms Found.Cls.ofModel
#print axioms Found.Cls.toModel
#print axioms Found.Cls.classify
#print axioms Found.Cls.classify_model
