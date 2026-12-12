/-
  found/ArithBridge — bridge from the existing coding file (BetaChain:
  Chinese remainder theorem and Gödel's β function, copied unchanged into
  found/BetaChain.lean) to the language of first-order arithmetic used by
  the PA/HA items (T83–T85).

  * First-order arithmetic: terms 0, S, +, ·, variables; formulas with =,
    ⊥, →, ∧, ∨, ∀, ∃; the standard model ℕ with Lean core operations.
  * BetaChain's hand-built operations agree with the core operations of
    the standard model: pre = pred, sb = monus, up = q·m + r (re-exported).
  * The remainder `BetaChain.rem` is defined in arithmetic by the Δ₀-shaped
    formula  Rem(m,n,r) :≡ ∃q ∃k (n = q·m + r ∧ r + S k = m), and β by
    Beta(c,d,i,y) :≡ Rem((i+1)·d+1, c, y): both are exact (↔) bridges.
  * Hence the β-lemma holds in the standard model of the arithmetic
    language: every finite sequence is coded by two numbers via the formula
    Beta.  Gödel's incompleteness itself is not in any existing file; it
    stays open as T85 (representability and diagonal lemma remain).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.BetaChain

namespace Found

namespace Arith

inductive Tm where
  | var : Nat → Tm
  | zero : Tm
  | succ : Tm → Tm
  | add : Tm → Tm → Tm
  | mul : Tm → Tm → Tm

inductive Fm where
  | eq : Tm → Tm → Fm
  | bot : Fm
  | imp : Fm → Fm → Fm
  | and : Fm → Fm → Fm
  | or : Fm → Fm → Fm
  | all : Fm → Fm
  | ex : Fm → Fm

def cons (x : Nat) (ρ : Nat → Nat) : Nat → Nat
  | 0 => x
  | n + 1 => ρ n

def eval (ρ : Nat → Nat) : Tm → Nat
  | .var n => ρ n
  | .zero => 0
  | .succ t => Nat.succ (eval ρ t)
  | .add a b => eval ρ a + eval ρ b
  | .mul a b => eval ρ a * eval ρ b

/-- truth in the standard model -/
def sat : (Nat → Nat) → Fm → Prop
  | ρ, .eq a b => eval ρ a = eval ρ b
  | _, .bot => False
  | ρ, .imp a b => sat ρ a → sat ρ b
  | ρ, .and a b => sat ρ a ∧ sat ρ b
  | ρ, .or a b => sat ρ a ∨ sat ρ b
  | ρ, .all a => ∀ x, sat (cons x ρ) a
  | ρ, .ex a => ∃ x, sat (cons x ρ) a

/-! ## BetaChain operations = core operations of the standard model -/

theorem pre_is_pred (k : Nat) : BetaChain.pre k = Nat.pred k := BetaChain.pre_eq k
theorem sb_is_sub (m n : Nat) : BetaChain.sb m n = m - n := BetaChain.sb_eq m n
theorem up_is_affine (m r q : Nat) : BetaChain.up m q r = q * m + r := BetaChain.up_eq m r q

/-! ## Rem and Beta as arithmetic formulas -/

/-- Rem(m, n, r) with m, n, r the variables 0, 1, 2:
    ∃q ∃k (n = q·m + r ∧ r + S k = m); under the two binders k = 0, q = 1,
    m = 2, n = 3, r = 4 -/
def RemF : Fm :=
  .ex (.ex (.and (.eq (.var 3) (.add (.mul (.var 1) (.var 2)) (.var 4)))
                 (.eq (.add (.var 4) (.succ (.var 0))) (.var 2))))

def env3 (a b c : Nat) : Nat → Nat := cons a (cons b (cons c (fun _ => 0)))

/-- the bridge for the remainder -/
theorem rem_bridge (m' n r : Nat) : sat (env3 (m' + 1) n r) RemF ↔ BetaChain.rem (m' + 1) n = r :=
  ⟨fun ⟨q, k, hn, hk⟩ => Eq.trans (congrArg (BetaChain.rem (m' + 1)) hn) (BetaChain.rem_div m' q r k hk),
   fun h => match BetaChain.rem_spec m' n with
     | ⟨q, r', k, hn, hk, hr⟩ =>
       have e : r' = r := Eq.trans (Eq.symm hr) h
       by cases e; exact ⟨q, k, hn, hk⟩⟩

/-- the modulus (i+1)·d+1 of the β function, as an arithmetic term in d, i -/
def mdT (d i : Tm) : Tm := .succ (.mul (.succ i) d)

theorem mdT_eval (ρ : Nat → Nat) (d i : Tm) :
    eval ρ (mdT d i) = BetaChain.md (eval ρ d) (eval ρ i) := rfl

/-- Beta(c, d, i, y) with variables 0..3:  Rem((i+1)·d+1, c, y), written out -/
def BetaF : Fm :=
  .ex (.ex (.and (.eq (.var 2) (.add (.mul (.var 1) (mdT (.var 3) (.var 4))) (.var 5)))
                 (.eq (.add (.var 5) (.succ (.var 0))) (mdT (.var 3) (.var 4)))))

def env4 (a b c e : Nat) : Nat → Nat := cons a (cons b (cons c (cons e (fun _ => 0))))

/-- the bridge for Gödel's β function -/
theorem beta_bridge (c d i y : Nat) : sat (env4 c d i y) BetaF ↔ BetaChain.beta c d i = y :=
  ⟨fun ⟨q, k, hn, hk⟩ =>
     Eq.trans (congrArg (BetaChain.rem (BetaChain.md d i)) hn)
       (BetaChain.rem_div ((i + 1) * d) q y k hk),
   fun h => match BetaChain.rem_spec ((i + 1) * d) c with
     | ⟨q, r', k, hn, hk, hr⟩ =>
       have e : r' = y := Eq.trans (Eq.symm hr) h
       by cases e; exact ⟨q, k, hn, hk⟩⟩

/-- the β-lemma in the standard model of arithmetic: every finite sequence
  a 0, …, a n is coded by c, d through the formula Beta -/
theorem beta_lemma_arith (a : Nat → Nat) (n : Nat) :
    ∃ c d, ∀ i e, i + e = n → sat (env4 c d i (a i)) BetaF :=
  match BetaChain.beta_lemma a n with
  | ⟨c, d, h⟩ => ⟨c, d, fun i e k => (beta_bridge c d i (a i)).mpr (h i e k)⟩

end Arith

end Found

#print axioms Found.Arith.pre_is_pred
#print axioms Found.Arith.sb_is_sub
#print axioms Found.Arith.up_is_affine
#print axioms Found.Arith.rem_bridge
#print axioms Found.Arith.mdT_eval
#print axioms Found.Arith.beta_bridge
#print axioms Found.Arith.beta_lemma_arith
