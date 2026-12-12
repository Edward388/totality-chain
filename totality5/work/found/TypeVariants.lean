/-
  T195. found/TypeVariants — type-theory variants as points on existing
  coordinates:
  * Session types: protocols with send/receive/choice/offer/end; duality is
    an involution and swaps the roles — the line to linear logic's negation
    (T68: session types = propositions of linear logic, Caires–Pfenning).
  * Linear type theory: the residuated/closed coordinate (T68, T150).
  * Modal / cohesive type theory: modalities as (co)monads on the type
    coordinate — □ as an idempotent comonad is S4 (T67) (cited for cohesion).
  * Parametricity: relational interpretation (cited).

  Lean 4 core only, hand-written proofs, no axioms.
-/

namespace Found

namespace Session

inductive S where
  | stop : S
  | send : Nat → S → S      -- !T.s  (message type index)
  | recv : Nat → S → S      -- ?T.s
  | choose : S → S → S      -- ⊕
  | offer : S → S → S       -- &

def dual : S → S
  | .stop => .stop
  | .send t s => .recv t (dual s)
  | .recv t s => .send t (dual s)
  | .choose a b => .offer (dual a) (dual b)
  | .offer a b => .choose (dual a) (dual b)

theorem dual_dual : (s : S) → dual (dual s) = s
  | .stop => rfl
  | .send t s => congrArg (S.send t) (dual_dual s)
  | .recv t s => congrArg (S.recv t) (dual_dual s)
  | .choose a b => by show S.choose (dual (dual a)) (dual (dual b)) = _; rw [dual_dual a, dual_dual b]
  | .offer a b => by show S.offer (dual (dual a)) (dual (dual b)) = _; rw [dual_dual a, dual_dual b]

/-- the "linear negation" reading: ⊕ ↔ &, ! ↔ ? (sizes agree) -/
def size : S → Nat
  | .stop => 0
  | .send _ s => size s + 1
  | .recv _ s => size s + 1
  | .choose a b => size a + size b + 1
  | .offer a b => size a + size b + 1

theorem size_dual : (s : S) → size (dual s) = size s
  | .stop => rfl
  | .send _ s => congrArg (· + 1) (size_dual s)
  | .recv _ s => congrArg (· + 1) (size_dual s)
  | .choose a b => by show size (dual a) + size (dual b) + 1 = _; rw [size_dual a, size_dual b]; rfl
  | .offer a b => by show size (dual a) + size (dual b) + 1 = _; rw [size_dual a, size_dual b]; rfl

end Session

end Found

#print axioms Found.Session.dual_dual
#print axioms Found.Session.size_dual
