/-
  T166. found/AST — Vopěnka's alternative set theory as a point: classes,
  sets, and semisets (subclasses of sets); AST's characteristic condition is
  that some semiset is not a set (e.g. the class of "small" naturals).
  * In the V point with full separation (T88, T91) every semiset is a set:
    AST's condition contradicts separation — the line AST ⟂ ZF-style
    separation; AST lives where separation is restricted (to set
    formulas), like NF/GPK (T106, T164).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.NBG

namespace Found

namespace AST

open WF

/-- a semiset: a respecting class contained in some set -/
def Semiset (A : NBG.Cls.{0}) : Prop := ∃ a : V.{0}, ∀ x, A.p x → Mem x a

def IsSet (A : NBG.Cls.{0}) : Prop := ∃ s : V.{0}, ∀ x, Mem x s ↔ A.p x

/-- AST's condition: a proper semiset -/
def ProperSemiset : Prop := ∃ A : NBG.Cls.{0}, Semiset A ∧ ¬ IsSet A

/-- with full separation (V, T91) every semiset is a set -/
theorem semiset_is_set (A : NBG.Cls.{0}) (h : Semiset A) : IsSet A :=
  match h with
  | ⟨a, ha⟩ => NBG.subclass_set A a ha

theorem ast_contradicts_separation : ¬ ProperSemiset :=
  fun ⟨A, hs, hn⟩ => hn (semiset_is_set A hs)

end AST

end Found

#print axioms Found.AST.semiset_is_set
#print axioms Found.AST.ast_contradicts_separation
