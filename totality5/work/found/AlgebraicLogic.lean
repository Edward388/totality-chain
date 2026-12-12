/-
  T191. found/AlgebraicLogic — algebraic logic as a point: the
  Lindenbaum–Tarski algebra of a theory Γ (formulas, a ≤ b :⟺ Γ ⊢ a → b)
  is a Heyting algebra (preorder form, so no quotient is needed).
  * Algebraic completeness: a formula valid in every Heyting algebra is
    intuitionistically derivable (soundness is T65) — Heyting-valued
    semantics ↔ intuitionistic derivability.
  * The same construction with the DNE hypotheses (T66) gives the Boolean
    case; Stone duality and cylindric/polyadic algebras are cited lines.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Classical

namespace Found

namespace Prp

def LT (Γ : Form → Prop) : HA.{0} where
  car := Form
  le a b := PD true Γ (.imp a b)
  le_refl _ := .impI h0
  le_trans h k := .impI (.impE (wk k) (.impE (wk h) h0))
  top := .imp .bot .bot
  bot := .bot
  meet := .and
  join := .or
  imp := .imp
  le_top _ := .impI (.impI h0)
  bot_le _ := .impI (.botE rfl h0)
  meet_l _ _ := .impI (.andE1 h0)
  meet_r _ _ := .impI (.andE2 h0)
  meet_univ h k := .impI (.andI (.impE (wk h) h0) (.impE (wk k) h0))
  join_l _ _ := .impI (.orI1 h0)
  join_r _ _ := .impI (.orI2 h0)
  join_univ h k := .impI (.orE h0 (.impE (wk (wk h)) h0) (.impE (wk (wk k)) h0))
  imp_adj := ⟨fun h => .impI (.impI (.impE (wk (wk h)) (.andI h1 h0))),
              fun h => .impI (.impE (.impE (wk h) (.andE1 h0)) (.andE2 h0))⟩

theorem interp_LT (Γ : Form → Prop) : (φ : Form) → interp (LT Γ) Form.var Form.bot φ = φ
  | .var _ => rfl
  | .bot => rfl
  | .and a b => by
    show Form.and (interp (LT Γ) Form.var Form.bot a) (interp (LT Γ) Form.var Form.bot b) = _
    rw [interp_LT Γ a, interp_LT Γ b]
  | .or a b => by
    show Form.or (interp (LT Γ) Form.var Form.bot a) (interp (LT Γ) Form.var Form.bot b) = _
    rw [interp_LT Γ a, interp_LT Γ b]
  | .imp a b => by
    show Form.imp (interp (LT Γ) Form.var Form.bot a) (interp (LT Γ) Form.var Form.bot b) = _
    rw [interp_LT Γ a, interp_LT Γ b]

/-- algebraic completeness: valid in every Heyting algebra ⇒ derivable -/
theorem completeness (φ : Form)
    (h : ∀ (H : HA.{0}) (v : Nat → H.car), H.le H.top (interp H v H.bot φ)) :
    PD true (fun _ => False) φ := by
  have k : PD true (fun _ => False) (.imp (.imp .bot .bot) (interp (LT (fun _ => False)) Form.var Form.bot φ)) :=
    h (LT (fun _ => False)) Form.var
  rw [interp_LT] at k
  exact .impE k (.impI h0)

/-- and soundness (T65) closes the circle -/
theorem heyting_iff (φ : Form) :
    PD true (fun _ => False) φ ↔ ∀ (H : HA.{0}) (v : Nat → H.car), H.le H.top (interp H v H.bot φ) :=
  ⟨fun d H v => valid H d v H.bot (fun _ => H.bot_le), completeness φ⟩

end Prp

end Found

#print axioms Found.Prp.LT
#print axioms Found.Prp.interp_LT
#print axioms Found.Prp.completeness
#print axioms Found.Prp.heyting_iff
