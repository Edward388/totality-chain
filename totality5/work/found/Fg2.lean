/-
  T185 (Fagin: NP = ESO), part 2. found/Fg2 — nondeterministic Turing
  machines with a one-way infinite tape (Sipser's convention: moving left
  at cell 0 stays at cell 0): symbols are natural numbers (0 = blank), the
  transition relation is a finite list of moves for each (state, symbol);
  configurations (state, tape as a function, head), steps stated
  relationally (the new tape agrees pointwise with the updated tape),
  runs with step counts; polynomial bounds.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Fg1

namespace Found

namespace Fg

structure NTM where
  δ : Nat → Nat → List (Nat × Nat × Bool)
  q0 : Nat
  acc : Nat

structure Cfg where
  q : Nat
  tape : Nat → Nat
  h : Nat

/-- the head position after a move right (true) or left (false) -/
def newH (h : Nat) : Bool → Nat
  | true => h + 1
  | false => match h with
    | 0 => 0
    | k + 1 => k

/-- the tape after writing w at the head -/
def wrt (tape : Nat → Nat) (h w : Nat) (i : Nat) : Nat :=
  match Nat.decEq i h with
  | isTrue _ => w
  | isFalse _ => tape i

/-- one step: some move (q', w, d) of (state, scanned symbol) -/
def Step (M : NTM) (c c' : Cfg) : Prop :=
  ∃ q' w d, (q', w, d) ∈ M.δ c.q (c.tape c.h) ∧ c'.q = q' ∧ (∀ i, c'.tape i = wrt c.tape c.h w i) ∧ c'.h = newH c.h d

inductive Steps (M : NTM) : Nat → Cfg → Cfg → Prop
  | zero (c : Cfg) : Steps M 0 c c
  | succ {t : Nat} {c c' c'' : Cfg} : Step M c c' → Steps M t c' c'' → Steps M (t + 1) c c''

theorem steps_trans {M : NTM} {s t : Nat} {c c' c'' : Cfg} (h1 : Steps M s c c') (h2 : Steps M t c' c'') :
    Steps M (s + t) c c'' := by
  induction h1 with
  | zero => rw [Nat.zero_add]; exact h2
  | succ st _ ih => rw [Nat.succ_add]; exact .succ st (ih h2)

/-- the symbol at position i of a word (blank beyond) -/
def wAt : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: l, i + 1 => wAt l i

def initC (M : NTM) (w : List Nat) : Cfg := ⟨M.q0, wAt w, 0⟩

/-- a polynomial bound c·(len + 1)^k -/
def pbound (c k len : Nat) : Nat := c * (len + 1) ^ k

end Fg

end Found

#print axioms Found.Fg.steps_trans
