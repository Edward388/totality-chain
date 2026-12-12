/-
  hodge/Descent.lean — T41 cycle 156: descent of the Hodge condition along X_m → X_{m′}, every m.

  Lean 4 core plus hodge/Pullback (tsum_scale, len_map), QRChain (add_right_cancel'), lib/Semi.
    mul_cancel     k·A = k·B, k ≥ 1  ⇒  A = B   (by hand; Nat.eq_of_mul_eq_mul_left avoided)
    descent        2T^{(m)}_t(e·c) = |c|·m  ⇒  2T^{(m′)}_t(c) = |c|·m′      (m = e·m′)
  With Pullback.pull_hodge: e·c is a Hodge character of X_m iff c is one of X_{m′}, twist by twist.
  Reading: an open character of X_m with all entries divisible by e comes from an open character of
  X_{m/e}; the certified open cases (m = 32 … 78) all contain the entry 1, so none is a pullback.
-/
import hodge.Pullback

namespace Descent
open FTAChain FrobChain QRChain ESChain FermatGens Pullback

theorem mul_cancel (e' : Nat) : ∀ A B : Nat, (e' + 1) * A = (e' + 1) * B → A = B
  | 0, 0, _ => rfl
  | 0, B + 1, h => by
      have h' : 0 = (e' + 1) * B + e' + 1 := h
      exact Nat.noConfusion h'
  | A + 1, 0, h => by
      have h' : (e' + 1) * A + e' + 1 = 0 := h
      exact Nat.noConfusion h'
  | A + 1, B + 1, h => by
      have h' : (e' + 1) * A + (e' + 1) = (e' + 1) * B + (e' + 1) := h
      have := mul_cancel e' A B (add_right_cancel' _ _ _ h')
      rw [this]

/-- **Descent of a Hodge character.** -/
theorem descent (e' m' t : Nat) (c : List Nat)
    (h : tsum ((e' + 1) * (m' + 1)) t (c.map (fun x => (e' + 1) * x))
      + tsum ((e' + 1) * (m' + 1)) t (c.map (fun x => (e' + 1) * x))
      = (c.map (fun x => (e' + 1) * x)).length * ((e' + 1) * (m' + 1))) :
    tsum (m' + 1) t c + tsum (m' + 1) t c = c.length * (m' + 1) := by
  rw [tsum_scale, len_map] at h
  apply mul_cancel e'
  have e1 : (e' + 1) * (tsum (m' + 1) t c + tsum (m' + 1) t c)
      = (e' + 1) * tsum (m' + 1) t c + (e' + 1) * tsum (m' + 1) t c := by lib_nat
  have e2 : (e' + 1) * (c.length * (m' + 1)) = c.length * ((e' + 1) * (m' + 1)) := by lib_nat
  rw [e1, e2]; exact h

end Descent

#print axioms Descent.mul_cancel
#print axioms Descent.descent
