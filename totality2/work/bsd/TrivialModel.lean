/-
  bsd/TrivialModel.lean — T39 cycle 151: the trivial bound |a_p| ≤ p for every Weierstrass model
  y² + B(x) y + Q(x) = P(x) at every odd prime (generalises BSDChain.trivial_bound from 11a).

  Lean 4 core plus bsd/CountModel, BSDChain (legV_le_two, sum_le_two). Hand proofs.

    model_upper    #E(F_p) = affM + 1 ≤ 2p + 1
    model_lower    1 ≤ #E(F_p)
    model_trivial  #E(F_p) ≤ p + 1 + p and p + 1 ≤ #E(F_p) + p, i.e. −p ≤ a_p ≤ p
-/
import bsd.CountModel
import BSDChain

namespace TrivialModel
open FTAChain FrobChain QRChain ESChain CountModel BSDChain

theorem model_upper (h : Nat) (hp : Pr (h + h + 1)) (B Q P : Nat → Nat) :
    affM B Q P (h + h + 1) + 1 ≤ 2 * (h + h + 1) + 1 := by
  rw [count_model h hp B Q P, Nat.add_comm 1]
  exact Nat.add_le_add_right (sum_le_two _ _ (fun x => legV_le_two _ _)) 1

theorem model_lower (B Q P : Nat → Nat) (p : Nat) : 1 ≤ affM B Q P p + 1 :=
  Nat.le_add_left 1 _

/-- **|a_p| ≤ p for every model y² + B(x)y + Q(x) = P(x) and every odd prime p.** -/
theorem model_trivial (h : Nat) (hp : Pr (h + h + 1)) (B Q P : Nat → Nat) :
    affM B Q P (h + h + 1) + 1 ≤ (h + h + 1) + 1 + (h + h + 1) ∧
    (h + h + 1) + 1 ≤ (affM B Q P (h + h + 1) + 1) + (h + h + 1) := by
  refine ⟨?_, ?_⟩
  · have e : (h + h + 1) + 1 + (h + h + 1) = 2 * (h + h + 1) + 1 := by
      rw [Nat.add_right_comm, Nat.two_mul]
    rw [e]; exact model_upper h hp B Q P
  · rw [Nat.add_comm (affM B Q P (h + h + 1) + 1)]
    exact Nat.add_le_add_left (model_lower B Q P _) _

end TrivialModel

#print axioms TrivialModel.model_upper
#print axioms TrivialModel.model_lower
#print axioms TrivialModel.model_trivial
