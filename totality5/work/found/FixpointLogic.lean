/-
  T177. found/FixpointLogic — least fixed-point logic (LFP) as a point:
  first-order formulas plus least fixed points of positive operators; the
  fixed point is T171's lfp on pairs (reused), and transitive closure is
  LFP-definable: TC = μT. E(x,y) ∨ ∃z (E(x,z) ∧ T(z,y)) equals E⁺.

  Lean 4 core only, hand-written proofs, no axioms.
  CIC dependence: impredicative Prop (the lfp of T171).
-/
import found.ModalMu

namespace Found

namespace LFP

universe u

variable {A : Type u} (E : A → A → Prop)

inductive Plus : A → A → Prop where
  | one {x y} : E x y → Plus x y
  | step {x z y} : E x z → Plus z y → Plus x y

def tcOp (T : A × A → Prop) : A × A → Prop :=
  fun p => E p.1 p.2 ∨ ∃ z, E p.1 z ∧ T (z, p.2)

theorem tcOp_mono : Mu.Mono (tcOp E) :=
  fun h _ x => x.elim Or.inl (fun ⟨z, e, t⟩ => Or.inr ⟨z, e, h _ t⟩)

theorem tc_lfp (x y : A) : Mu.lfp (tcOp E) (x, y) ↔ Plus E x y := by
  constructor
  · intro h
    exact h (fun p => Plus E p.1 p.2) (fun p hp => hp.elim (fun e => .one e)
      (fun ⟨z, e, t⟩ => .step e t))
  · intro h
    induction h with
    | one e => exact Mu.f_lfp_le (tcOp_mono E) _ (Or.inl e)
    | step e _ ih => exact Mu.f_lfp_le (tcOp_mono E) _ (Or.inr ⟨_, e, ih⟩)

end LFP

end Found

#print axioms Found.LFP.tcOp_mono
#print axioms Found.LFP.tc_lfp
