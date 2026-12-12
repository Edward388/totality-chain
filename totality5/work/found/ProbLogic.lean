/-
  T174. found/ProbLogic — probability logic as a point: a finite outcome
  space (a list, a parameter), events = Boolean predicates (the classical
  truth values on decidable events), the counting measure (numerator over
  the length of the list).
  * Inclusion–exclusion: μ(A ∨ B) + μ(A ∧ B) = μ(A) + μ(B).
  * Complement: μ(A) + μ(¬A) = |Ω|.  Monotonicity: A ⊆ B ⇒ μ(A) ≤ μ(B).
  Real-valued and σ-additive probability (Kolmogorov) and probabilistic
  logics with ℝ are lines to Bishop's analysis (T118, cited).

  Lean 4 core only, hand-written proofs, no axioms.
-/

namespace Found

namespace Prob

universe u

variable {Ω : Type u}

def ind (b : Bool) : Nat := match b with | true => 1 | false => 0

def mu (A : Ω → Bool) : List Ω → Nat
  | [] => 0
  | w :: l => ind (A w) + mu A l

theorem rearr (c x d y : Nat) : (c + x) + (d + y) = (c + d) + (x + y) := by
  rw [Nat.add_assoc, Nat.add_left_comm x d y, ← Nat.add_assoc]

theorem incl_excl (A B : Ω → Bool) : (l : List Ω) →
    mu (fun w => A w || B w) l + mu (fun w => A w && B w) l = mu A l + mu B l
  | [] => rfl
  | w :: l => by
    have ih := incl_excl A B l
    show (ind (A w || B w) + mu (fun w => A w || B w) l) + (ind (A w && B w) + mu (fun w => A w && B w) l) =
        (ind (A w) + mu A l) + (ind (B w) + mu B l)
    rw [rearr (ind (A w || B w)) _ (ind (A w && B w)) _, rearr (ind (A w)) _ (ind (B w)) _, ih]
    cases A w <;> cases B w <;> rfl

theorem complement (A : Ω → Bool) : (l : List Ω) → mu A l + mu (fun w => !A w) l = l.length
  | [] => rfl
  | w :: l => by
    have ih := complement A l
    show (ind (A w) + mu A l) + (ind (!A w) + mu (fun w => !A w) l) = l.length + 1
    rw [rearr (ind (A w)) _ (ind (!A w)) _, ih]
    cases A w
    · show 0 + 1 + l.length = l.length + 1
      rw [Nat.add_comm]
    · show 1 + 0 + l.length = l.length + 1
      rw [Nat.add_comm]

theorem monotone (A B : Ω → Bool) (h : ∀ w, A w = true → B w = true) : (l : List Ω) → mu A l ≤ mu B l
  | [] => Nat.le_refl 0
  | w :: l => by
    have ih := monotone A B h l
    show ind (A w) + mu A l ≤ ind (B w) + mu B l
    cases ha : A w with
    | true => rw [h w ha]; exact Nat.add_le_add (Nat.le_refl 1) ih
    | false => exact Nat.add_le_add (Nat.zero_le _) ih

end Prob

end Found

#print axioms Found.Prob.rearr
#print axioms Found.Prob.incl_excl
#print axioms Found.Prob.complement
#print axioms Found.Prob.monotone
