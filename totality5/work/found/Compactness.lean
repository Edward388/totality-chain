/-
  T94. found/Compactness — compactness as a point (propositional, known
  range; Löwenheim–Skolem and first-order compactness are cited).
  * Finiteness: a derivation from Γ uses a finite list of hypotheses from Γ
    (constructive extraction by Prop-elimination on the cases).
  * Strong completeness: Γ ⊢ φ ⟺ φ is ⊤ in every Heyting algebra under every
    valuation that makes all of Γ ⊤ (Lindenbaum algebra of Γ, T191).
  * Compactness: semantic consequence from Γ is consequence from a finite
    subset.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.AlgebraicLogic

namespace Found

namespace Prp

theorem mem_app_l {α : Type} {x : α} {l₁ l₂ : List α} (h : x ∈ l₁) : x ∈ l₁ ++ l₂ := by
  induction h with
  | head => exact .head _
  | tail _ _ ih => exact .tail _ ih

theorem mem_app_r {α : Type} {x : α} (l₁ : List α) {l₂ : List α} (h : x ∈ l₂) : x ∈ l₁ ++ l₂ := by
  induction l₁ with
  | nil => exact h
  | cons _ _ ih => exact .tail _ ih

theorem mem_app_inv {α : Type} {x : α} : (l₁ l₂ : List α) → x ∈ l₁ ++ l₂ → x ∈ l₁ ∨ x ∈ l₂
  | [], _, h => Or.inr h
  | _ :: l, l₂, h => by
    cases h with
    | head => exact Or.inl (.head _)
    | tail _ h' => exact (mem_app_inv l l₂ h').elim (fun k => Or.inl (.tail _ k)) Or.inr

/-- drop the discharged hypothesis -/
theorem prune {Γ : Form → Prop} (a : Form) : (l : List Form) → (∀ x, x ∈ l → x = a ∨ Γ x) →
    ∃ l' : List Form, (∀ x, x ∈ l' → Γ x) ∧ ∀ x, x ∈ l → x = a ∨ x ∈ l'
  | [], _ => ⟨[], (fun _ (h : _ ∈ ([] : List Form)) => nomatch h), (fun _ (h : _ ∈ ([] : List Form)) => nomatch h)⟩
  | y :: l, h =>
    match prune a l (fun x m => h x (.tail _ m)) with
    | ⟨l', h1, h2⟩ =>
      (h y (.head _)).elim
        (fun e => ⟨l', h1, fun x m => by
          cases m with
          | head => exact Or.inl e
          | tail _ m' => exact h2 x m'⟩)
        (fun g => ⟨y :: l', fun x m => by
            cases m with
            | head => exact g
            | tail _ m' => exact h1 x m',
          fun x m => by
            cases m with
            | head => exact Or.inr (.head _)
            | tail _ m' => exact (h2 x m').elim Or.inl (fun k => Or.inr (.tail _ k))⟩)

/-- finiteness of derivations -/
theorem finite_hyps {I : Bool} {Γ : Form → Prop} {φ : Form} (d : PD I Γ φ) :
    ∃ l : List Form, (∀ x, x ∈ l → Γ x) ∧ PD I (fun x => x ∈ l) φ := by
  induction d with
  | @hyp _ a g =>
    refine ⟨[a], ⟨fun x (m : x ∈ [a]) => ?_, .hyp (.head _)⟩⟩
    cases m with
    | head => exact g
    | tail _ m' => exact nomatch m'
  | botE e _ ih => match ih with | ⟨l, h, d⟩ => exact ⟨l, h, .botE e d⟩
  | andI _ _ iha ihb => match iha, ihb with
    | ⟨l₁, h₁, d₁⟩, ⟨l₂, h₂, d₂⟩ =>
      exact ⟨l₁ ++ l₂, fun x m => (mem_app_inv l₁ l₂ m).elim (h₁ x) (h₂ x),
        .andI (mono d₁ (fun _ k => mem_app_l k)) (mono d₂ (fun _ k => mem_app_r l₁ k))⟩
  | andE1 _ ih => match ih with | ⟨l, h, d⟩ => exact ⟨l, h, .andE1 d⟩
  | andE2 _ ih => match ih with | ⟨l, h, d⟩ => exact ⟨l, h, .andE2 d⟩
  | orI1 _ ih => match ih with | ⟨l, h, d⟩ => exact ⟨l, h, .orI1 d⟩
  | orI2 _ ih => match ih with | ⟨l, h, d⟩ => exact ⟨l, h, .orI2 d⟩
  | @orE _ a b _ _ _ _ ih iha ihb =>
    match ih, iha, ihb with
    | ⟨l, h, d⟩, ⟨la, ha, da⟩, ⟨lb, hb, db⟩ =>
      match prune a la ha, prune b lb hb with
      | ⟨la', ha1, ha2⟩, ⟨lb', hb1, hb2⟩ =>
        exact ⟨l ++ (la' ++ lb'),
          fun x m => (mem_app_inv _ _ m).elim (h x) (fun m' => (mem_app_inv _ _ m').elim (ha1 x) (hb1 x)),
          .orE (mono d (fun _ k => mem_app_l k))
            (mono da (fun x k => (ha2 x k).elim Or.inl (fun k' => Or.inr (mem_app_r l (mem_app_l k')))))
            (mono db (fun x k => (hb2 x k).elim Or.inl (fun k' => Or.inr (mem_app_r l (mem_app_r la' k')))))⟩
  | @impI _ a _ _ ih =>
    match ih with
    | ⟨l, h, d⟩ => match prune a l h with
      | ⟨l', h1, h2⟩ => exact ⟨l', h1, .impI (mono d (fun x k => (h2 x k).elim Or.inl Or.inr))⟩
  | impE _ _ ihf iha => match ihf, iha with
    | ⟨l₁, h₁, d₁⟩, ⟨l₂, h₂, d₂⟩ =>
      exact ⟨l₁ ++ l₂, fun x m => (mem_app_inv l₁ l₂ m).elim (h₁ x) (h₂ x),
        .impE (mono d₁ (fun _ k => mem_app_l k)) (mono d₂ (fun _ k => mem_app_r l₁ k))⟩

/-- semantic consequence in all Heyting algebras -/
def Cons (Γ : Form → Prop) (φ : Form) : Prop :=
  ∀ (H : HA.{0}) (v : Nat → H.car), (∀ ψ, Γ ψ → H.le H.top (interp H v H.bot ψ)) →
    H.le H.top (interp H v H.bot φ)

/-- strong completeness -/
theorem strong_completeness (Γ : Form → Prop) (φ : Form) : Cons Γ φ → PD true Γ φ := by
  intro h
  have k : PD true Γ (.imp (.imp .bot .bot) (interp (LT Γ) Form.var Form.bot φ)) :=
    h (LT Γ) Form.var (fun ψ g => by
      show PD true Γ (.imp (.imp .bot .bot) (interp (LT Γ) Form.var Form.bot ψ))
      rw [interp_LT]
      exact .impI (.hyp (Or.inr g)))
  rw [interp_LT] at k
  exact .impE k (.impI h0)

/-- compactness: consequence from Γ is consequence from a finite part of Γ -/
theorem compactness (Γ : Form → Prop) (φ : Form) (h : Cons Γ φ) :
    ∃ l : List Form, (∀ x, x ∈ l → Γ x) ∧ Cons (fun x => x ∈ l) φ :=
  match finite_hyps (strong_completeness Γ φ h) with
  | ⟨l, hl, d⟩ => ⟨l, hl, fun H v hv => soundness H d v H.bot (fun _ => H.bot_le) H.top hv⟩

end Prp

end Found

#print axioms Found.Prp.prune
#print axioms Found.Prp.finite_hyps
#print axioms Found.Prp.strong_completeness
#print axioms Found.Prp.compactness
#print axioms Found.Prp.mem_app_l
#print axioms Found.Prp.mem_app_r
#print axioms Found.Prp.mem_app_inv
