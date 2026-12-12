/-
  T209 (Lawvere–Mitchell), direction B, part 11. found/EtB11 — every model
  of ETCS gives a model of Mac Lane set theory without foundation and
  choice (extensionality, empty set, pairing, union, power set, infinity,
  Δ₀-separation): the candidate sets are the nodes of internal graphs,
  equality is bisimilarity and membership is "equivalent to a node below".

  Lean 4 core only, hand-written proofs, no axioms (classical logic only as
  the parameter K).
-/
import found.EtB10

namespace Found

namespace ETB

namespace ETCS

variable (E : ETCS)

theorem maclane_of_etcs (K : CP.Classical') :
    -- equality is an equivalence respected by membership
    (∀ a, Eqv E a a) ∧ (∀ a b, Eqv E a b → Eqv E b a) ∧ (∀ a b c, Eqv E a b → Eqv E b c → Eqv E a c) ∧
    (∀ a a' b b', Eqv E a a' → Eqv E b b' → MemN E a b → MemN E a' b') ∧
    -- extensionality
    (∀ a b, (∀ c, MemN E c a ↔ MemN E c b) → Eqv E a b) ∧
    -- empty set, pairing, union, power set
    (∃ c, ∀ d, MemN E d c → False) ∧
    (∀ a b, ∃ c, ∀ d, MemN E d c ↔ Eqv E d a ∨ Eqv E d b) ∧
    (∀ a, ∃ c, ∀ d, MemN E d c ↔ ∃ y, MemN E y a ∧ MemN E d y) ∧
    (∀ a, ∃ c, ∀ d, MemN E d c ↔ ∀ e, MemN E e d → MemN E e a) ∧
    -- infinity
    (∃ w, (∃ e, MemN E e w ∧ ∀ d, MemN E d e → False) ∧
      ∀ y, MemN E y w → ∃ z, MemN E z w ∧ ∀ d, MemN E d z ↔ MemN E d y ∨ Eqv E d y) ∧
    -- Δ₀-separation
    (∀ (φ : KP.D0) (ρ : Nat → Nd E) a, ∃ c, ∀ d, MemN E d c ↔ MemN E d a ∧ satN E φ (consN E d ρ)) :=
  ⟨fun a => eqv_refl E K a.G a.x, fun _ _ h => eqv_symm E K h, fun _ _ _ h1 h2 => eqv_trans E K h1 h2,
   fun _ _ _ _ ea eb m => memN_r E K eb (memN_l E K ea m),
   fun _ _ h => ext E K h,
   match empty E K with | ⟨c, h, _⟩ => ⟨c, h⟩,
   fun a b => match pairing E K a b with | ⟨c, h, _⟩ => ⟨c, h⟩,
   fun a => match union E K a with | ⟨c, h, _⟩ => ⟨c, h⟩,
   fun a => match power E K a with | ⟨c, h, _⟩ => ⟨c, h⟩,
   match infinity E K with | ⟨w, h, _⟩ => ⟨w, h⟩,
   fun φ ρ a => match separation E K φ ρ a with | ⟨c, h, _⟩ => ⟨c, h⟩⟩

end ETCS

end ETB

end Found

#print axioms Found.ETB.ETCS.maclane_of_etcs
