/-
  T167. found/Ackermann — Ackermann's set theory as a point: classes of the
  sets of one universe level become sets one level up (the reflection-style
  principle of Ackermann, realized by the universe U of T104).
  * For every class φ of V₀-sets (no respect needed: membership is via ≈ to a lift), the set
    {x ∈ U | x ≈ lift a for some a with φ a} ∈ V₁ has exactly the lifted
    members of φ (separation in V₁, T88; lift, T104).
  Ackermann's theory is conservative over ZF (Lévy/Reinhardt, cited line).

  Lean 4 core only, hand-written proofs, no axioms.
  CIC dependence: universe hierarchy, impredicative Prop (separation).
-/
import found.Grothendieck

namespace Found

namespace Ack

open WF

def classSet (φ : V.{0} → Prop) : V.{1} :=
  IZF.sep Groth.U (fun x => ∃ a : V.{0}, Eq' x (Groth.lift a) ∧ φ a)

theorem classSet_spec (φ : V.{0} → Prop) (x : V.{1}) :
    Mem x (classSet φ) ↔ ∃ a : V.{0}, Eq' x (Groth.lift a) ∧ φ a :=
  ⟨fun m => ((IZF.sep_spec _ _ (fun _ _ e ⟨a, ea, pa⟩ => ⟨a, eq_trans _ _ _ (eq_symm _ _ e) ea, pa⟩) x).mp m).2,
   fun h => (IZF.sep_spec _ _ (fun _ _ e ⟨a, ea, pa⟩ => ⟨a, eq_trans _ _ _ (eq_symm _ _ e) ea, pa⟩) x).mpr
     ⟨match h with | ⟨a, ea, _⟩ => ⟨a, ea⟩, h⟩⟩

/-- in particular, a class's lifted members are exactly the lifts of its members -/
theorem lift_mem (φ : V.{0} → Prop) (a : V.{0}) (h : φ a) :
    Mem (Groth.lift a) (classSet φ) := (classSet_spec φ _).mpr ⟨a, eq_refl _, h⟩

end Ack

end Found

#print axioms Found.Ack.classSet_spec
#print axioms Found.Ack.lift_mem
