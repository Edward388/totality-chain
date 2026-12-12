/-
  T113. found/ModalExt — deontic logic and extensions as points on the
  relation coordinate R (T67, T72 reused).

  * Deontic D: □p → ◇p  ⟺  R serial (every world has a successor).
  * D is the condition "seriality" on R, between K (none) and T (reflexive):
    reflexive ⇒ serial.  Deontic modalities are the same □ with this value.
  * Epistemic/temporal extensions are T72's (common knowledge, tense
    adjunctions) — reused, not re-proved.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.TemporalEpistemic

namespace Found

namespace Modal

universe u

variable {W : Type u} (R : W → W → Prop)

def Serial : Prop := ∀ w, ∃ v, R w v

theorem d_iff_serial :
    (∀ (V : W → Nat → Prop) w, sat R V w (.imp (.box (.var 0)) (.dia (.var 0)))) ↔ Serial R :=
  ⟨fun h w => match h (fun _ _ => True) w (fun _ _ => trivial) with
     | ⟨v, r, _⟩ => ⟨v, r⟩,
   fun hs _ w x => match hs w with
     | ⟨v, r⟩ => ⟨v, r, x v r⟩⟩

theorem refl_serial (hr : Refl R) : Serial R := fun w => ⟨w, hr w⟩

end Modal

end Found

#print axioms Found.Modal.d_iff_serial
#print axioms Found.Modal.refl_serial
