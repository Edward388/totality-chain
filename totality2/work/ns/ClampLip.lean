/-
  ns/ClampLip.lean — T37 goal NS-CN1c-6 (the clamp is 1-Lipschitz): if |a − b| ≤ d then |clamp a − clamp b| ≤ d,
  one side at a time (ns/BoxClamp.clamp_cases).
    lip_one     clamp a − clamp b ≤ d
    clamp_lip   both sides
  Lean 4 core plus ns/ClampFix. Proofs by hand.
-/
import ns.ClampFix

namespace ClampLip
open LibRat LibRing BoxClamp ClampFix

local notation "A" => ratR.add
local notation "N" => ratR.neg

/-- **One side of the Lipschitz bound.** -/
theorem lip_one (ρ a b d : Q) (hρ : ratPos.nn ρ) (hd : ratPos.nn d) (h1 : ratPos.nn (A d (N (A a (N b))))) :
    ratPos.nn (A d (N (A (clampQ ρ a) (N (clampQ ρ b))))) := by
  have hb := clamp_box ρ b hρ
  rcases clamp_cases ρ a with ⟨ea, _, ha2⟩ | ⟨ea, _⟩ | ⟨ea, ha⟩
  · rw [ea]
    rcases clamp_cases ρ b with ⟨eb, _, _⟩ | ⟨eb, hy⟩ | ⟨eb, _⟩
    · rw [eb]
      exact h1
    · rw [eb]
      exact nn_of_eq (ratPos.nn_add _ _ h1 hy) (by lib_ring)
    · rw [eb]
      exact nn_of_eq (ratPos.nn_add _ _ hd ha2) (by lib_ring)
  · rw [ea]
    exact nn_of_eq (ratPos.nn_add _ _ hd hb.1) (by lib_ring)
  · rw [ea]
    rcases clamp_cases ρ b with ⟨eb, _, _⟩ | ⟨eb, hy⟩ | ⟨eb, _⟩
    · rw [eb]
      exact nn_of_eq (ratPos.nn_add _ _ h1 ha) (by lib_ring)
    · rw [eb]
      exact nn_of_eq (ratPos.nn_add _ _ (ratPos.nn_add _ _ h1 ha) hy) (by lib_ring)
    · rw [eb]
      exact nn_of_eq hd (by lib_ring)

/-- **The clamp is 1-Lipschitz.** -/
theorem clamp_lip (ρ a b d : Q) (hρ : ratPos.nn ρ) (hd : ratPos.nn d)
    (h1 : ratPos.nn (A d (N (A a (N b))))) (h2 : ratPos.nn (A d (A a (N b)))) :
    ratPos.nn (A d (N (A (clampQ ρ a) (N (clampQ ρ b))))) ∧ ratPos.nn (A d (A (clampQ ρ a) (N (clampQ ρ b)))) := by
  refine ⟨lip_one ρ a b d hρ hd h1, ?_⟩
  have h2' : ratPos.nn (A d (N (A b (N a)))) := nn_of_eq h2 (by lib_ring)
  exact nn_of_eq (lip_one ρ b a d hρ hd h2') (by lib_ring)

end ClampLip

#print axioms ClampLip.lip_one
#print axioms ClampLip.clamp_lip
