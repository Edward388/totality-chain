/-
  T186. found/Presburger — weak arithmetics as points: the arithmetic
  language (T85a) restricted to + only (Presburger), · only (Skolem), or to
  bounded quantifiers (Δ₀, the base of IΔ₀ and Buss's S¹₂).
  * Fragments: predicates on terms (mul-free / add-free), closed under the
    arithmetic language's evaluation (reused).
  * Δ₀ truth in ℕ is decidable, constructively, by bounded search
    (structural recursion) — the reason bounded arithmetic is "feasible".
  Decidability of Presburger (quantifier elimination) is cited.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.ArithBridge

namespace Found

namespace Weak

open Arith

def mulFree : Tm → Prop
  | .var _ => True
  | .zero => True
  | .succ t => mulFree t
  | .add a b => mulFree a ∧ mulFree b
  | .mul _ _ => False

def addFree : Tm → Prop
  | .var _ => True
  | .zero => True
  | .succ t => addFree t
  | .add _ _ => False
  | .mul a b => addFree a ∧ addFree b

inductive D0 where
  | eq : Tm → Tm → D0
  | neg : D0 → D0
  | and : D0 → D0 → D0
  | or : D0 → D0 → D0
  | ball : Tm → D0 → D0      -- ∀x < t (x = variable 0 inside)
  | bex : Tm → D0 → D0       -- ∃x < t

def sat : (Nat → Nat) → D0 → Prop
  | ρ, .eq a b => eval ρ a = eval ρ b
  | ρ, .neg φ => ¬ sat ρ φ
  | ρ, .and φ ψ => sat ρ φ ∧ sat ρ ψ
  | ρ, .or φ ψ => sat ρ φ ∨ sat ρ ψ
  | ρ, .ball t φ => ∀ x, x < eval ρ t → sat (cons x ρ) φ
  | ρ, .bex t φ => ∃ x, x < eval ρ t ∧ sat (cons x ρ) φ

def Dec (p : Prop) : Prop := p ∨ ¬ p

theorem nat_dec_eq : (a b : Nat) → Dec (a = b)
  | 0, 0 => Or.inl rfl
  | 0, _ + 1 => Or.inr (fun e => Nat.noConfusion e)
  | _ + 1, 0 => Or.inr (fun e => Nat.noConfusion e)
  | a + 1, b + 1 => (nat_dec_eq a b).elim (fun e => Or.inl (congrArg Nat.succ e))
      (fun n => Or.inr (fun e => n (Nat.succ.inj e)))

theorem lt_succ_cases {x n : Nat} (h : x < n + 1) : x < n ∨ x = n :=
  match Nat.lt_or_ge x n with
  | Or.inl l => Or.inl l
  | Or.inr g => Or.inr (Nat.le_antisymm (Nat.le_of_lt_succ h) g)

theorem bounded_all (P : Nat → Prop) (hP : ∀ x, Dec (P x)) : ∀ n, Dec (∀ x, x < n → P x)
  | 0 => Or.inl (fun _ h => (Nat.not_lt_zero _ h).elim)
  | n + 1 => (bounded_all P hP n).elim
      (fun h => (hP n).elim
        (fun pn => Or.inl (fun x hx => (lt_succ_cases hx).elim (h x) (fun e => e ▸ pn)))
        (fun npn => Or.inr (fun k => npn (k n (Nat.lt_succ_self n)))))
      (fun nh => Or.inr (fun k => nh (fun x hx => k x (Nat.lt_succ_of_lt hx))))

theorem bounded_ex (P : Nat → Prop) (hP : ∀ x, Dec (P x)) : ∀ n, Dec (∃ x, x < n ∧ P x)
  | 0 => Or.inr (fun ⟨_, h, _⟩ => Nat.not_lt_zero _ h)
  | n + 1 => (bounded_ex P hP n).elim
      (fun ⟨x, hx, px⟩ => Or.inl ⟨x, Nat.lt_succ_of_lt hx, px⟩)
      (fun nh => (hP n).elim (fun pn => Or.inl ⟨n, Nat.lt_succ_self n, pn⟩)
        (fun npn => Or.inr (fun ⟨x, hx, px⟩ => (lt_succ_cases hx).elim
          (fun l => nh ⟨x, l, px⟩) (fun e => npn (e ▸ px)))))

/-- Δ₀ truth in ℕ is decidable -/
theorem d0_decidable : (φ : D0) → ∀ ρ, Dec (sat ρ φ)
  | .eq _ _, _ => nat_dec_eq _ _
  | .neg φ, ρ => (d0_decidable φ ρ).elim (fun h => Or.inr (fun n => n h)) (fun n => Or.inl n)
  | .and φ ψ, ρ => (d0_decidable φ ρ).elim
      (fun h => (d0_decidable ψ ρ).elim (fun k => Or.inl ⟨h, k⟩) (fun nk => Or.inr (fun p => nk p.2)))
      (fun nh => Or.inr (fun p => nh p.1))
  | .or φ ψ, ρ => (d0_decidable φ ρ).elim (fun h => Or.inl (Or.inl h))
      (fun nh => (d0_decidable ψ ρ).elim (fun k => Or.inl (Or.inr k))
        (fun nk => Or.inr (fun p => p.elim nh nk)))
  | .ball _ φ, ρ => bounded_all _ (fun x => d0_decidable φ (cons x ρ)) _
  | .bex _ φ, ρ => bounded_ex _ (fun x => d0_decidable φ (cons x ρ)) _

end Weak

end Found

#print axioms Found.Weak.nat_dec_eq
#print axioms Found.Weak.lt_succ_cases
#print axioms Found.Weak.bounded_all
#print axioms Found.Weak.bounded_ex
#print axioms Found.Weak.d0_decidable
