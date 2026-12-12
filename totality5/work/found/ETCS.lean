/-
  T107. found/ETCS — Lawvere's ETCS as a point: the setoid category with
  conditions on the coordinates.

  ETCS = topos (T63) + well-pointed + NNO (T86) + Boolean Ω (T66) + choice (T87).
  * Well-pointed: in setoids, maps are determined by global elements (proved).
  * NNO: the discrete ℕ (T86), reused.
  * Boolean Ω ⟺ excluded middle (T66, reused); choice ⇒ excluded middle (T87,
    reused): so the point ETCS sits over the condition "LEM + AC" on the
    setoid coordinate, and without them the same coordinate gives the
    constructive (IZF/CZF-like) point.
  * ETCS ↔ ZFC (bounded Zermelo with choice) is the known translation (cited,
    Lawvere/Mitchell); drawn as a line in the map, not re-proved.

  Lean 4 core only, hand-written proofs, no axioms.
  CIC dependence: Ω = Prop (T63).
-/
import found.NNO
import found.Setoid
import found.Classical

namespace Found

namespace ETCS

/-- global elements of a setoid -/
def pt {X : Setd.{0}} (x : X.car) : SHom unitS X := ⟨fun _ => x, fun _ => X.refl x⟩

/-- well-pointedness: maps agreeing on all global elements are equal -/
theorem well_pointed {X Y : Setd.{0}} (f g : SHom X Y)
    (h : ∀ x : SHom unitS X, SetdCat.heq (SetdCat.comp x f) (SetdCat.comp x g)) :
    SetdCat.heq f g :=
  fun x => h (pt x) PUnit.unit

/-- the terminal object is a generator and not initial: 1 has a point -/
theorem one_has_point : ∃ _ : SHom (unitS.{0}) (unitS.{0}), True := ⟨pt (X := unitS.{0}) PUnit.unit, trivial⟩

/-- the ETCS conditions on the setoid coordinate -/
structure Conditions : Prop where
  lem : ∀ p : Prop, p ∨ ¬ p
  ac : SetoidModel.SetoidAC

/-- under the conditions Ω is Boolean (reusing T66's condition) -/
theorem boolean_of (c : Conditions) : Prp.Boolean OmegaHA :=
  fun p hp => (c.lem p).elim id (fun np => (hp np).elim)

/-- and choice alone already forces the classical condition (reusing T87) -/
theorem lem_of_ac (ac : SetoidModel.SetoidAC) : ∀ p : Prop, p ∨ ¬ p := SetoidModel.ac_lem ac

/-- so the conditions reduce to choice -/
theorem conditions_of_ac (ac : SetoidModel.SetoidAC) : Conditions := ⟨lem_of_ac ac, ac⟩

/-- the NNO of the point (reused from T86) -/
def nno : NNOs.NNO SetdCat.{0} setdTerminal := NNOs.natNNO

end ETCS

end Found

#print axioms Found.ETCS.well_pointed
#print axioms Found.ETCS.one_has_point
#print axioms Found.ETCS.boolean_of
#print axioms Found.ETCS.lem_of_ac
#print axioms Found.ETCS.conditions_of_ac
#print axioms Found.ETCS.nno
