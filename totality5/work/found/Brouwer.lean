/-
  T197. found/Brouwer — Brouwer's intuitionism as a point: choice sequences
  (Baire space ℕ → ℕ, the core's function space on the NNO) with the weak
  continuity condition WC-N as a parameter condition.
  * WC-N: if ∀α ∃n P(α,n) then for each α there are m, n such that every β
    agreeing with α below m has P(β,n).
  * WC-N refutes excluded middle for "α is identically 0" (Π⁰₁ LEM):
    the clash Brouwer ⟂ classical, as a condition clash.
  Fan theorem / bar induction are further conditions (cited); Markov's
  principle (T198) is the Russian point that Brouwer rejects.

  Lean 4 core only, hand-written proofs, no axioms (WC-N is a hypothesis).
-/

namespace Found

namespace Brouwer

def Agree (α β : Nat → Nat) (m : Nat) : Prop := ∀ k, k < m → α k = β k

def WCN : Prop :=
  ∀ P : (Nat → Nat) → Nat → Prop, (∀ α, ∃ n, P α n) →
    ∀ α, ∃ m n, ∀ β, Agree α β m → P β n

def zero : Nat → Nat := fun _ => 0

/-- β: zero below m, one from m on -/
def bump : Nat → Nat → Nat
  | 0, _ => 1
  | _ + 1, 0 => 0
  | m + 1, k + 1 => bump m k

theorem bump_lt : (m k : Nat) → k < m → bump m k = 0
  | 0, _, h => (Nat.not_lt_zero _ h).elim
  | _ + 1, 0, _ => rfl
  | m + 1, k + 1, h => bump_lt m k (Nat.lt_of_succ_lt_succ h)

theorem bump_self : (m : Nat) → bump m m = 1
  | 0 => rfl
  | m + 1 => bump_self m

theorem bump_agree (m : Nat) : Agree zero (bump m) m := fun k h => (bump_lt m k h).symm

theorem bump_not_zero (m : Nat) : ¬ ∀ k, bump m k = 0 := fun h =>
  Nat.noConfusion ((bump_self m).symm.trans (h m))

/-- WC-N refutes ∀α (α ≡ 0 ∨ ¬ α ≡ 0) -/
theorem wcn_not_lem (hw : WCN) : ¬ ∀ α : Nat → Nat, (∀ k, α k = 0) ∨ ¬ (∀ k, α k = 0) := by
  intro lem
  let P : (Nat → Nat) → Nat → Prop := fun α n =>
    (n = 0 ∧ ∀ k, α k = 0) ∨ (n = 1 ∧ ¬ ∀ k, α k = 0)
  have hP : ∀ α, ∃ n, P α n := fun α =>
    (lem α).elim (fun h => ⟨0, Or.inl ⟨rfl, h⟩⟩) (fun h => ⟨1, Or.inr ⟨rfl, h⟩⟩)
  match hw P hP zero with
  | ⟨m, n, h⟩ =>
    have hz : P zero n := h zero (fun _ _ => rfl)
    have hb : P (bump m) n := h (bump m) (bump_agree m)
    exact hz.elim
      (fun ⟨e0, _⟩ => hb.elim (fun ⟨_, hk⟩ => bump_not_zero m hk)
        (fun ⟨e1, _⟩ => Nat.noConfusion (e0.symm.trans e1)))
      (fun ⟨_, nz⟩ => nz (fun _ => rfl))

end Brouwer

end Found

#print axioms Found.Brouwer.bump_lt
#print axioms Found.Brouwer.bump_agree
#print axioms Found.Brouwer.bump_not_zero
#print axioms Found.Brouwer.wcn_not_lem
#print axioms Found.Brouwer.bump_self
