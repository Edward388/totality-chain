/-
  T216. found/Krivine — Krivine's classical realizability as a point of the
  chart: a realizability structure (terms, stacks, push, application, the
  control operator cc, continuations k_π) with a pole (a free parameter: a
  set of processes closed under anti-evaluation). Formulas are falsity
  values (predicates on stacks, i.e. values of the power operation Ω^Π);
  a term realizes a formula when it is orthogonal to every stack of it.
  * modus ponens is sound: realizers of A → B and A give one of B;
  * cc realizes Peirce's law ((A → B) → A) → A for every A, B — the line to
    the classical point (T66); without cc this is the intuitionistic
    realizability point (T96);
  * with the empty pole, realizability collapses to two-valued truth
    (a formula is true iff its falsity value is empty, and → is the Boolean
    implication).
  Krivine's realizability models of ZF with dependent choice (T89) are
  internal theorems of the point (out of scope).

  Lean 4 core only, hand-written proofs, no axioms.
-/

namespace Found

namespace Krivine

/-- a realizability structure with a pole -/
structure KS where
  Tm : Type
  Stk : Type
  push : Tm → Stk → Stk
  app : Tm → Tm → Tm
  cc : Tm
  k : Stk → Tm
  pole : Tm → Stk → Prop
  sat_app : ∀ t u π, pole t (push u π) → pole (app t u) π
  sat_cc : ∀ t π, pole t (push (k π) π) → pole cc (push t π)
  sat_k : ∀ t π ρ, pole t π → pole (k π) (push t ρ)

variable (K : KS)

/-- formulas as falsity values -/
abbrev Fal := K.Stk → Prop

/-- t realizes A -/
def Real (A : Fal K) (t : K.Tm) : Prop := ∀ π, A π → K.pole t π

/-- falsity value of an implication -/
def Arr (A B : Fal K) : Fal K := fun π => ∃ t ρ, Real K A t ∧ B ρ ∧ π = K.push t ρ

/-- modus ponens -/
theorem mp (A B : Fal K) (t u : K.Tm) (ht : Real K (Arr K A B) t) (hu : Real K A u) :
    Real K B (K.app t u) :=
  fun π hπ => K.sat_app t u π (ht _ ⟨u, π, hu, hπ, rfl⟩)

/-- the continuation k_ρ realizes A → B whenever ρ is a stack of A -/
theorem k_real (A B : Fal K) (ρ : K.Stk) (hρ : A ρ) : Real K (Arr K A B) (K.k ρ) :=
  fun _ ⟨u, σ, hu, _, e⟩ => e ▸ K.sat_k u ρ σ (hu ρ hρ)

/-- cc realizes Peirce's law -/
theorem peirce (A B : Fal K) : Real K (Arr K (Arr K (Arr K A B) A) A) K.cc :=
  fun _ ⟨t, ρ, ht, hρ, e⟩ => e ▸ K.sat_cc t ρ (ht _ ⟨K.k ρ, ρ, k_real K A B ρ hρ, hρ, rfl⟩)

/-! ## the empty pole: two-valued truth -/

/-- a formula is true when its falsity value is empty -/
def True' (A : Fal K) : Prop := ∀ π, ¬ A π

theorem empty_real (h0 : ∀ t π, ¬ K.pole t π) (A : Fal K) (t : K.Tm) : Real K A t ↔ True' K A :=
  ⟨fun h π a => h0 t π (h π a), fun h π a => False.elim (h π a)⟩

theorem empty_arr (h0 : ∀ t π, ¬ K.pole t π) (A B : Fal K) :
    True' K (Arr K A B) ↔ (True' K A → True' K B) :=
  ⟨fun h ha ρ hb => h _ ⟨K.cc, ρ, (empty_real K h0 A K.cc).2 ha, hb, rfl⟩,
   fun h _ ⟨t, ρ, ht, hb, _⟩ => h ((empty_real K h0 A t).1 ht) ρ hb⟩

end Krivine

end Found

#print axioms Found.Krivine.mp
#print axioms Found.Krivine.k_real
#print axioms Found.Krivine.peirce
#print axioms Found.Krivine.empty_real
#print axioms Found.Krivine.empty_arr
