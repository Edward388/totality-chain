/-
  T205. found/HOL — Church's simple type theory / HOL as a point: types
  over ι (individuals, a parameter) and o (propositions) interpreted in the
  core's setoid stem: o ↦ Ω, σ → τ ↦ exponential (T59).
  * Extensionality (functional and Boolean) holds in the model by the core's
    equality (no funext/propext axioms).
  * HOL's classical axiom is the LEM condition on Ω (T66); the Hilbert ε
    of Isabelle/HOL is the choice condition (T87) — both as parameters.

  Lean 4 core only, hand-written proofs, no axioms.
  CIC dependence: Ω = ULift Prop.
-/
import found.Core
import found.Classical

namespace Found

namespace HOL

open Core

inductive Ty where
  | ι : Ty
  | o : Ty
  | arr : Ty → Ty → Ty

def interp (I : Setd.{0}) : Ty → Setd.{0}
  | .ι => I
  | .o => OmegaU
  | .arr a b => expS (interp I a) (interp I b)

/-- functional extensionality in every function type -/
theorem fun_ext (I : Setd.{0}) (a b : Ty) (f g : (interp I (.arr a b)).car)
    (h : ∀ x, (interp I b).eqv (f.fn x) (g.fn x)) : (interp I (.arr a b)).eqv f g := h

/-- Boolean extensionality: propositions equal iff equivalent -/
theorem bool_ext (I : Setd.{0}) (p q : (interp I .o).car) (h : p.down ↔ q.down) : (interp I .o).eqv p q := h

/-- the classical axiom of HOL is the LEM condition, i.e. Ω Boolean (T66) -/
theorem classical_condition (lem : ∀ p : Prop, p ∨ ¬ p) : Prp.Boolean OmegaHA :=
  fun p hp => (lem p).elim id (fun n => (hp n).elim)

end HOL

end Found

#print axioms Found.HOL.fun_ext
#print axioms Found.HOL.bool_ext
#print axioms Found.HOL.classical_condition
