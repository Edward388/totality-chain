/-
  T182. found/Automata — finite automata as a point on the relation
  coordinate (transition relations labelled by letters).
  * NFA (any state type) and its subset construction (states = predicates on
    states, i.e. the core's power Ω^Q): the DFA accepts exactly the NFA's
    language (by induction on words).
  * Pushdown and cellular automata are further values (stack / grid state
    types) — recorded as lines, not re-proved here.

  Lean 4 core only, hand-written proofs, no axioms.
  CIC dependence: subset states = Q → Prop (Prop-valued predicates, not impredicative Prop).
-/

namespace Found

namespace Auto

universe u v

structure NFA (α : Type u) where
  Q : Type v
  start : Q → Prop
  δ : Q → α → Q → Prop
  acc : Q → Prop

variable {α : Type u}

/-- NFA runs: reach q' from q reading w -/
inductive Run (N : NFA.{u, v} α) : N.Q → List α → N.Q → Prop where
  | nil (q : N.Q) : Run N q [] q
  | cons {q q' q''} (a : α) (w : List α) : N.δ q a q' → Run N q' w q'' → Run N q (a :: w) q''

def accepts (N : NFA.{u, v} α) (w : List α) : Prop := ∃ q q', N.start q ∧ Run N q w q' ∧ N.acc q'

/-- the subset DFA: a state is a set of NFA states -/
def step (N : NFA.{u, v} α) (S : N.Q → Prop) (a : α) : N.Q → Prop := fun q' => ∃ q, S q ∧ N.δ q a q'

def run (N : NFA.{u, v} α) : (N.Q → Prop) → List α → (N.Q → Prop)
  | S, [] => S
  | S, a :: w => run N (step N S a) w

def daccepts (N : NFA.{u, v} α) (w : List α) : Prop := ∃ q, run N N.start w q ∧ N.acc q

theorem run_spec (N : NFA.{u, v} α) : (w : List α) → ∀ (S : N.Q → Prop) (q' : N.Q),
    run N S w q' ↔ ∃ q, S q ∧ Run N q w q'
  | [], S, q' => ⟨fun h => ⟨q', h, .nil q'⟩, fun ⟨_, hs, r⟩ => by cases r; exact hs⟩
  | a :: w, S, q' =>
    ⟨fun h => match (run_spec N w (step N S a) q').mp h with
       | ⟨q1, ⟨q0, hs, d⟩, r⟩ => ⟨q0, hs, .cons a w d r⟩,
     fun ⟨q0, hs, r⟩ => by
       cases r with
       | cons _ _ d r' => exact (run_spec N w (step N S a) q').mpr ⟨_, ⟨q0, hs, d⟩, r'⟩⟩

/-- the subset construction accepts exactly the NFA language -/
theorem subset_construction (N : NFA.{u, v} α) (w : List α) : daccepts N w ↔ accepts N w :=
  ⟨fun ⟨q', h, a⟩ => match (run_spec N w N.start q').mp h with
     | ⟨q, s, r⟩ => ⟨q, q', s, r, a⟩,
   fun ⟨q, q', s, r, a⟩ => ⟨q', (run_spec N w N.start q').mpr ⟨q, s, r⟩, a⟩⟩

end Auto

end Found

#print axioms Found.Auto.run_spec
#print axioms Found.Auto.subset_construction
