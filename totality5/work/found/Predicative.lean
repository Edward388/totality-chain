/-
  T199. found/Predicative — predicativism (Weyl, Feferman) as a point: the
  comprehension coordinate restricted to formulas quantifying only over
  numbers (arithmetical, ACA₀-style), with impredicative definitions
  replaced by inductive generation.
  * Arithmetical formulas over decidable atoms; their extensions are closed
    under ∧, ∨, ¬ and number quantifiers (structural).
  * Weyl's example: the impredicative definition of ℕ ("in every set
    containing 0 and closed under successor", quantifying over all sets) is
    equivalent to the predicative one ("reached by finitely many
    successors"): the impredicative ∀X can be eliminated here.
  Feferman's predicative ordinal Γ₀ is the ordinal-analysis line (T124, cited).

  Lean 4 core only, hand-written proofs, no axioms.
  CIC dependence: imp_nat is stated with impredicative Prop (used only by one instantiation).
-/

namespace Found

namespace Pred

inductive AF where
  | atom : (Nat → Nat → Bool) → AF        -- decidable relation of (bound var, parameter)
  | neg : AF → AF
  | and : AF → AF → AF
  | or : AF → AF → AF
  | ex : AF → AF                          -- ∃k, with k becoming the new parameter
  | all : AF → AF

def sat : AF → Nat → Nat → Prop
  | .atom r, x, p => r x p = true
  | .neg a, x, p => ¬ sat a x p
  | .and a b, x, p => sat a x p ∧ sat b x p
  | .or a b, x, p => sat a x p ∨ sat b x p
  | .ex a, x, _ => ∃ k, sat a x k
  | .all a, x, _ => ∀ k, sat a x k

/-- the extension of a predicative formula: a set of numbers -/
def ext (a : AF) (p : Nat) : Nat → Prop := fun x => sat a x p

theorem ext_and (a b : AF) (p x : Nat) : ext (.and a b) p x ↔ ext a p x ∧ ext b p x := Iff.rfl
theorem ext_neg (a : AF) (p x : Nat) : ext (.neg a) p x ↔ ¬ ext a p x := Iff.rfl
theorem ext_ex (a : AF) (p x : Nat) : ext (.ex a) p x ↔ ∃ k, ext a k x := Iff.rfl

/-! Weyl: impredicative ℕ vs predicative ℕ -/

def imp_nat (n : Nat) : Prop := ∀ X : Nat → Prop, X 0 → (∀ k, X k → X (k + 1)) → X n

def iter : Nat → Nat
  | 0 => 0
  | k + 1 => iter k + 1

def pred_nat (n : Nat) : Prop := ∃ k, iter k = n

theorem iter_id : (k : Nat) → iter k = k
  | 0 => rfl
  | k + 1 => congrArg (· + 1) (iter_id k)

theorem imp_to_pred (n : Nat) (h : imp_nat n) : pred_nat n :=
  h pred_nat ⟨0, rfl⟩ (fun _ ⟨j, e⟩ => ⟨j + 1, congrArg (· + 1) e⟩)

theorem pred_to_imp (n : Nat) (h : pred_nat n) : imp_nat n :=
  match h with
  | ⟨k, e⟩ => fun X h0 hs => e ▸ go X h0 hs k
where
  go (X : Nat → Prop) (h0 : X 0) (hs : ∀ k, X k → X (k + 1)) : (k : Nat) → X (iter k)
    | 0 => h0
    | k + 1 => hs _ (go X h0 hs k)

theorem weyl (n : Nat) : imp_nat n ↔ pred_nat n := ⟨imp_to_pred n, pred_to_imp n⟩

theorem all_pred (n : Nat) : pred_nat n := ⟨n, iter_id n⟩

end Pred

end Found

#print axioms Found.Pred.ext_and
#print axioms Found.Pred.ext_neg
#print axioms Found.Pred.ext_ex
#print axioms Found.Pred.weyl
#print axioms Found.Pred.all_pred
#print axioms Found.Pred.iter_id
#print axioms Found.Pred.imp_to_pred
#print axioms Found.Pred.pred_to_imp
