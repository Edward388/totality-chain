/-
  T143. found/Hilbert — Hilbert systems as a point of proof theory, and the
  line Hilbert ⟺ natural deduction (T65's PD, set contexts).

  * Hilbert calculus HD: axioms K, S, ∧/∨ introduction-elimination axioms,
    ex falso; the only rule is modus ponens.
  * Deduction theorem (by induction on Hilbert derivations).
  * HD Γ φ ⟺ PD true Γ φ (both directions).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Minimal

namespace Found

namespace Prp

inductive HD (Γ : Form → Prop) : Form → Prop where
  | hyp {a} : Γ a → HD Γ a
  | k (a b : Form) : HD Γ (.imp a (.imp b a))
  | s (a b c : Form) : HD Γ (.imp (.imp a (.imp b c)) (.imp (.imp a b) (.imp a c)))
  | andI (a b : Form) : HD Γ (.imp a (.imp b (.and a b)))
  | andE1 (a b : Form) : HD Γ (.imp (.and a b) a)
  | andE2 (a b : Form) : HD Γ (.imp (.and a b) b)
  | orI1 (a b : Form) : HD Γ (.imp a (.or a b))
  | orI2 (a b : Form) : HD Γ (.imp b (.or a b))
  | orE (a b c : Form) : HD Γ (.imp (.imp a c) (.imp (.imp b c) (.imp (.or a b) c)))
  | efq (a : Form) : HD Γ (.imp .bot a)
  | mp {a b} : HD Γ (.imp a b) → HD Γ a → HD Γ b

theorem hd_id (Γ : Form → Prop) (a : Form) : HD Γ (.imp a a) :=
  .mp (.mp (.s a (.imp a a) a) (.k a (.imp a a))) (.k a a)

/-- the deduction theorem -/
theorem deduction {Γ : Form → Prop} {a b : Form} (d : HD (ext Γ a) b) : HD Γ (.imp a b) := by
  induction d with
  | hyp g => exact g.elim (fun e => e ▸ hd_id Γ a) (fun g' => .mp (.k _ a) (.hyp g'))
  | k x y => exact .mp (.k _ a) (.k x y)
  | s x y z => exact .mp (.k _ a) (.s x y z)
  | andI x y => exact .mp (.k _ a) (.andI x y)
  | andE1 x y => exact .mp (.k _ a) (.andE1 x y)
  | andE2 x y => exact .mp (.k _ a) (.andE2 x y)
  | orI1 x y => exact .mp (.k _ a) (.orI1 x y)
  | orI2 x y => exact .mp (.k _ a) (.orI2 x y)
  | orE x y z => exact .mp (.k _ a) (.orE x y z)
  | efq x => exact .mp (.k _ a) (.efq x)
  | mp _ _ ihf iha => exact .mp (.mp (.s _ _ _) ihf) iha

/-- Hilbert ⇒ natural deduction -/
theorem hd_pd {Γ : Form → Prop} {φ : Form} (d : HD Γ φ) : PD true Γ φ := by
  induction d with
  | hyp g => exact .hyp g
  | k => exact .impI (.impI (.hyp (Or.inr (Or.inl rfl))))
  | s => exact .impI (.impI (.impI (.impE (.impE (.hyp (Or.inr (Or.inr (Or.inl rfl)))) (.hyp (Or.inl rfl)))
      (.impE (.hyp (Or.inr (Or.inl rfl))) (.hyp (Or.inl rfl))))))
  | andI => exact .impI (.impI (.andI (.hyp (Or.inr (Or.inl rfl))) (.hyp (Or.inl rfl))))
  | andE1 => exact .impI (.andE1 (.hyp (Or.inl rfl)))
  | andE2 => exact .impI (.andE2 (.hyp (Or.inl rfl)))
  | orI1 => exact .impI (.orI1 (.hyp (Or.inl rfl)))
  | orI2 => exact .impI (.orI2 (.hyp (Or.inl rfl)))
  | orE => exact .impI (.impI (.impI (.orE (.hyp (Or.inl rfl))
      (.impE (.hyp (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (.hyp (Or.inl rfl)))
      (.impE (.hyp (Or.inr (Or.inr (Or.inl rfl)))) (.hyp (Or.inl rfl))))))
  | efq => exact .impI (.botE rfl (.hyp (Or.inl rfl)))
  | mp _ _ ihf iha => exact .impE ihf iha

/-- natural deduction ⇒ Hilbert -/
theorem pd_hd {Γ : Form → Prop} {φ : Form} (d : PD true Γ φ) : HD Γ φ := by
  induction d with
  | hyp g => exact .hyp g
  | botE _ _ ih => exact .mp (.efq _) ih
  | andI _ _ iha ihb => exact .mp (.mp (.andI _ _) iha) ihb
  | andE1 _ ih => exact .mp (.andE1 _ _) ih
  | andE2 _ ih => exact .mp (.andE2 _ _) ih
  | orI1 _ ih => exact .mp (.orI1 _ _) ih
  | orI2 _ ih => exact .mp (.orI2 _ _) ih
  | orE _ _ _ ih iha ihb => exact .mp (.mp (.mp (.orE _ _ _) (deduction iha)) (deduction ihb)) ih
  | impI _ ih => exact deduction ih
  | impE _ _ ihf iha => exact .mp ihf iha

theorem hilbert_iff_nd (Γ : Form → Prop) (φ : Form) : HD Γ φ ↔ PD true Γ φ := ⟨hd_pd, pd_hd⟩

end Prp

end Found

#print axioms Found.Prp.hd_id
#print axioms Found.Prp.deduction
#print axioms Found.Prp.hd_pd
#print axioms Found.Prp.pd_hd
#print axioms Found.Prp.hilbert_iff_nd
