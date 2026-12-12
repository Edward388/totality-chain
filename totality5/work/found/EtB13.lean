/-
  T209 (Lawvere–Mitchell), direction B, part 13. found/EtB13 — every model
  of ETCS gives a model of bounded Zermelo set theory with choice (BZC,
  Mac Lane set theory): the candidate sets are the nodes of well-founded
  internal graphs, equality is bisimilarity and membership is "equivalent
  to a node below". Members of such nodes are again such nodes; all the
  constructions (empty set, pairing, union, power set, ω, Δ₀-separation,
  choice sets) stay among them, and foundation holds (a minimal node of the
  internal set of nodes equivalent to members).

  Lean 4 core only, hand-written proofs, no axioms (classical logic only as
  the parameter K).
-/
import found.EtB12

namespace Found

namespace ETB

namespace ETCS

variable (E : ETCS)

/-- foundation: a nonempty well-founded node has a member disjoint from it -/
theorem foundation (K : CP.Classical') (a : Nd E) (wa : WFG E a.G) (hne : ∃ u, MemN E u a) :
    ∃ m, MemN E m a ∧ ∀ d, MemN E d m → MemN E d a → False := by
  let G := a.G
  let L := Lc E K G G
  match comprE E K (Γ := []) (A := G.X) (.ex G.X (.and (edgeT E G (.var .z) (.cst a.x))
      (memT E (.pr (.var (.s .z)) (.var .z)) (.cst L)))) () with
  | ⟨S, hS⟩ =>
  have sm : ∀ y, Mem E y S ↔ ∃ y', Edge E G y' a.x ∧ EqvR G G y y' := fun y =>
    (hS y).trans ⟨fun ⟨y', h1, h2⟩ => ⟨y', h1, (Lc_spec E K G G y y').1 h2⟩,
      fun ⟨y', h1, h2⟩ => ⟨y', h1, (Lc_spec E K G G y y').2 h2⟩⟩
  match hne with
  | ⟨_, y0, hy0, _⟩ =>
  match wa S ⟨y0, (sm y0).2 ⟨y0, hy0, eqv_refl E K G y0⟩⟩ with
  | ⟨y, hy, hmin⟩ =>
  match (sm y).1 hy with
  | ⟨y', hy', eyy⟩ =>
  exact ⟨⟨G, y⟩, ⟨y', hy', eyy⟩, fun d ⟨z, hz, ed⟩ ⟨z', hz', ed'⟩ =>
    hmin z hz ((sm z).2 ⟨z', hz', eqv_trans E K (eqv_symm E K ed) ed'⟩)⟩

/-- the BZC (Mac Lane) model of an ETCS model, on well-founded nodes -/
theorem bzc_of_etcs (K : CP.Classical') :
    -- members of well-founded nodes are well-founded nodes
    (∀ a, WFG E a.G → ∀ d, MemN E d a → ∃ d', WFG E d'.G ∧ Eqv E d d') ∧
    -- equality is an equivalence respected by membership; extensionality
    (∀ a, Eqv E a a) ∧ (∀ a b, Eqv E a b → Eqv E b a) ∧ (∀ a b c, Eqv E a b → Eqv E b c → Eqv E a c) ∧
    (∀ a a' b b', Eqv E a a' → Eqv E b b' → MemN E a b → MemN E a' b') ∧
    (∀ a b, (∀ c, MemN E c a ↔ MemN E c b) → Eqv E a b) ∧
    -- empty set, pairing, union, power set
    (∃ c, WFG E c.G ∧ ∀ d, MemN E d c → False) ∧
    (∀ a b, WFG E a.G → WFG E b.G → ∃ c, WFG E c.G ∧ ∀ d, MemN E d c ↔ Eqv E d a ∨ Eqv E d b) ∧
    (∀ a, WFG E a.G → ∃ c, WFG E c.G ∧ ∀ d, MemN E d c ↔ ∃ y, MemN E y a ∧ MemN E d y) ∧
    (∀ a, WFG E a.G → ∃ c, WFG E c.G ∧ ∀ d, MemN E d c ↔ ∀ e, MemN E e d → MemN E e a) ∧
    -- infinity
    (∃ w, WFG E w.G ∧ (∃ e, MemN E e w ∧ ∀ d, MemN E d e → False) ∧
      ∀ y, MemN E y w → ∃ z, MemN E z w ∧ ∀ d, MemN E d z ↔ MemN E d y ∨ Eqv E d y) ∧
    -- Δ₀-separation
    (∀ (φ : KP.D0) (ρ : Nat → Nd E) a, WFG E a.G →
      ∃ c, WFG E c.G ∧ ∀ d, MemN E d c ↔ MemN E d a ∧ satN E φ (consN E d ρ)) ∧
    -- foundation
    (∀ a, WFG E a.G → (∃ u, MemN E u a) → ∃ m, MemN E m a ∧ ∀ d, MemN E d m → MemN E d a → False) ∧
    -- choice
    (∀ a, WFG E a.G → (∀ u, MemN E u a → ∃ z, MemN E z u) →
      (∀ u v, MemN E u a → MemN E v a → (∃ z, MemN E z u ∧ MemN E z v) → Eqv E u v) →
      ∃ c, WFG E c.G ∧ ∀ u, MemN E u a → ∃ z, MemN E z u ∧ MemN E z c ∧ ∀ z', MemN E z' u → MemN E z' c → Eqv E z' z) :=
  ⟨fun a wa _ ⟨y, _, ed⟩ => ⟨⟨a.G, y⟩, wa, ed⟩,
   fun a => eqv_refl E K a.G a.x, fun _ _ h => eqv_symm E K h, fun _ _ _ h1 h2 => eqv_trans E K h1 h2,
   fun _ _ _ _ ea eb m => memN_r E K eb (memN_l E K ea m),
   fun _ _ h => ext E K h,
   match empty E K with | ⟨c, h, w⟩ => ⟨c, w, h⟩,
   fun a b wa wb => match pairing E K a b with | ⟨c, h, w⟩ => ⟨c, w wa wb, h⟩,
   fun a wa => match union E K a with | ⟨c, h, w⟩ => ⟨c, w wa, h⟩,
   fun a wa => match power E K a with | ⟨c, h, w⟩ => ⟨c, w wa, h⟩,
   match infinity E K with | ⟨w, h, ww⟩ => ⟨w, ww, h⟩,
   fun φ ρ a wa => match separation E K φ ρ a with | ⟨c, h, w⟩ => ⟨c, w wa, h⟩,
   fun a wa hne => foundation E K a wa hne,
   fun a wa hne hdis => match choice_model E K a hne hdis with | ⟨c, h, w⟩ => ⟨c, w wa, h⟩⟩

end ETCS

end ETB

end Found

#print axioms Found.ETB.ETCS.foundation
#print axioms Found.ETB.ETCS.bzc_of_etcs
