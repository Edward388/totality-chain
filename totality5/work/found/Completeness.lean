/-
  T93. found/Completeness — completeness as a point of model theory,
  propositional and algebraic (known range; first-order Gödel/Kripke
  completeness is cited and needs prime filters / LEM in the metatheory).
  * Intuitionistic: ⊢ φ ⟺ valid in every Heyting algebra (T191, reused).
  * Classical: ⊢_c φ ⟺ valid in every Boolean Heyting algebra: soundness
    T66, completeness via the Lindenbaum algebra of the DNE theory, which is
    Boolean.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.AlgebraicLogic

namespace Found

namespace Prp

/-- the Lindenbaum algebra of the DNE theory is Boolean -/
theorem lt_dne_boolean : Boolean (LT (DNE (fun _ => False))) :=
  fun a => .hyp (dne_has _ a)

theorem interp_LT' (φ : Form) : interp (LT (DNE (fun _ => False))) Form.var Form.bot φ = φ :=
  interp_LT _ φ

/-- classical completeness for Boolean algebras -/
theorem classical_completeness (φ : Form)
    (h : ∀ (H : HA.{0}), Boolean H → ∀ v : Nat → H.car, H.le H.top (interp H v H.bot φ)) :
    CD (fun _ => False) φ := by
  have k : PD true (DNE (fun _ => False)) (.imp (.imp .bot .bot) (interp (LT (DNE (fun _ => False))) Form.var Form.bot φ)) :=
    h _ lt_dne_boolean Form.var
  rw [interp_LT'] at k
  exact .impE k (.impI h0)

theorem classical_iff (φ : Form) :
    CD (fun _ => False) φ ↔ ∀ (H : HA.{0}), Boolean H → ∀ v : Nat → H.car, H.le H.top (interp H v H.bot φ) :=
  ⟨fun d H hB v => cd_sound H hB d v, classical_completeness φ⟩

theorem intuitionistic_iff (φ : Form) :
    PD true (fun _ => False) φ ↔ ∀ (H : HA.{0}) (v : Nat → H.car), H.le H.top (interp H v H.bot φ) :=
  heyting_iff φ

end Prp

end Found

#print axioms Found.Prp.lt_dne_boolean
#print axioms Found.Prp.classical_completeness
#print axioms Found.Prp.classical_iff
#print axioms Found.Prp.intuitionistic_iff
#print axioms Found.Prp.interp_LT'
