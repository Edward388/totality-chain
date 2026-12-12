/-
  T198. found/Markov — Russian constructivism as a point: Markov's principle
  as a condition on the truth-value coordinate (for decidable predicates on
  ℕ, the core's NNO).
  * MP: P decidable ∧ ¬¬∃n P n ⇒ ∃n P n.
  * LEM ⇒ MP; MP ⟺ ¬¬-stability of Σ⁰₁ statements (decidable P).
  * Kleene realizability over K1 validates MP (cited; T96b) — the line
    Russian constructivism ↔ effective topos; Brouwer (T197) rejects it.

  Lean 4 core only, hand-written proofs, no axioms (MP, LEM are hypotheses).
-/

namespace Found

namespace Markov

def Dec (P : Nat → Prop) : Prop := ∀ n, P n ∨ ¬ P n

def MP : Prop := ∀ P : Nat → Prop, Dec P → ¬ ¬ (∃ n, P n) → ∃ n, P n

theorem lem_mp (lem : ∀ p : Prop, p ∨ ¬ p) : MP :=
  fun P _ h => (lem (∃ n, P n)).elim id (fun n => (h n).elim)

def Sigma1Stable : Prop := ∀ P : Nat → Prop, Dec P → (¬ ¬ ∃ n, P n) → ∃ n, P n

theorem mp_iff : MP ↔ Sigma1Stable := Iff.rfl

/-- MP gives: a decidable predicate that is not everywhere false has a witness -/
theorem mp_not_all (hm : MP) (P : Nat → Prop) (hd : Dec P) (h : ¬ ∀ n, ¬ P n) : ∃ n, P n :=
  hm P hd (fun ne => h (fun n hn => ne ⟨n, hn⟩))

end Markov

end Found

#print axioms Found.Markov.lem_mp
#print axioms Found.Markov.mp_iff
#print axioms Found.Markov.mp_not_all
