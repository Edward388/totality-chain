/-
  T141. found/FreeInfHybrid — free logic, infinitary logic, hybrid logic as
  points on existing coordinates (semantics as predicates on a domain or on
  worlds of the relation coordinate).

  * Free logic: quantifiers range over an existence predicate E; instantiation
    needs E t; plain instantiation fails (countermodel); with E empty
    (inclusive free logic) ∃x (x = x) fails.
  * Infinitary logic L_ω₁ω: countable conjunctions/disjunctions are ∀n/∃n over
    ℕ-indexed families; distributivity and De Morgan (constructive direction).
  * Hybrid logic: nominals true at exactly one world, @_i; laws
    @_i @_j φ ⟺ @_j φ and (@_i j ∧ @_j φ) → @_i φ.

  Lean 4 core only, hand-written proofs, no axioms.
-/

namespace Found

namespace FreeL

universe u

variable {M : Type u} (E : M → Prop)

def fall (φ : M → Prop) : Prop := ∀ x, E x → φ x
def fex (φ : M → Prop) : Prop := ∃ x, E x ∧ φ x

theorem free_inst (φ : M → Prop) (t : M) (h : fall E φ) (ht : E t) : φ t := h t ht

theorem plain_inst_fails :
    ¬ ∀ (φ : Bool → Prop) (t : Bool), fall (fun b => b = true) φ → φ t :=
  fun h => Bool.noConfusion (h (fun b => b = true) false (fun _ e => e))

theorem inclusive_empty : ¬ fex (fun (_ : Bool) => False) (fun x => x = x) :=
  fun ⟨_, e, _⟩ => e

end FreeL

namespace InfL

/-- countable conjunction and disjunction -/
def bigAnd (φ : Nat → Prop) : Prop := ∀ n, φ n
def bigOr (φ : Nat → Prop) : Prop := ∃ n, φ n

theorem and_bigOr (p : Prop) (φ : Nat → Prop) : (p ∧ bigOr φ) ↔ bigOr (fun n => p ∧ φ n) :=
  ⟨fun ⟨hp, n, h⟩ => ⟨n, hp, h⟩, fun ⟨n, hp, h⟩ => ⟨hp, n, h⟩⟩

theorem not_bigOr (φ : Nat → Prop) : ¬ bigOr φ ↔ bigAnd (fun n => ¬ φ n) :=
  ⟨fun h n hn => h ⟨n, hn⟩, fun h ⟨n, hn⟩ => h n hn⟩

end InfL

namespace Hybrid

universe u

variable {W : Type u}

/-- a nominal: true at exactly one world -/
structure Nominal (W : Type u) where
  w : W

def holds (i : Nominal W) (v : W) : Prop := v = i.w

def at_ (i : Nominal W) (φ : W → Prop) : W → Prop := fun _ => φ i.w

theorem at_at (i j : Nominal W) (φ : W → Prop) (v : W) : at_ i (at_ j φ) v ↔ at_ j φ v := Iff.rfl

theorem at_nominal (i j : Nominal W) (φ : W → Prop) (v : W) :
    at_ i (holds j) v → at_ j φ v → at_ i φ v :=
  fun e h => by
    show φ i.w
    rw [show i.w = j.w from e]
    exact h

theorem nominal_unique (i : Nominal W) (v v' : W) (h : holds i v) (h' : holds i v') : v = v' :=
  h.trans h'.symm

end Hybrid

end Found

#print axioms Found.FreeL.free_inst
#print axioms Found.FreeL.plain_inst_fails
#print axioms Found.FreeL.inclusive_empty
#print axioms Found.InfL.and_bigOr
#print axioms Found.InfL.not_bigOr
#print axioms Found.Hybrid.at_at
#print axioms Found.Hybrid.at_nominal
#print axioms Found.Hybrid.nominal_unique
