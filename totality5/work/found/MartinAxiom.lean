/-
  T189. found/MartinAxiom — Martin's axiom as a point: the
  Rasiowa–Sikorski lemma (its countable, provable case) on a poset of
  conditions (the forcing coordinate, T108):
  * given dense sets Dₙ with explicit extension maps eₙ (eₙ p ≤ p,
    eₙ p ∈ Dₙ), the recursive sequence pₙ₊₁ = eₙ pₙ is descending and meets
    every Dₙ; its upward closure is a filter meeting all Dₙ (generic for the
    family).
  MA_κ (κ < 𝔠 dense sets, ccc posets) is the condition beyond the countable
  case (cited); V = L and GCH are T169.

  Lean 4 core only, hand-written proofs, no axioms.
-/

namespace Found

namespace MA

universe u

variable {P : Type u} (le : P → P → Prop) (refl : ∀ p, le p p)
  (trans : ∀ {a b c}, le a b → le b c → le a c)

def seq (e : Nat → P → P) (p0 : P) : Nat → P
  | 0 => p0
  | n + 1 => e n (seq e p0 n)

theorem descending (e : Nat → P → P) (he : ∀ n p, le (e n p) p) (p0 : P) :
    ∀ n, le (seq e p0 (n + 1)) (seq e p0 n) := fun n => he n _

include refl trans in
theorem desc_le (e : Nat → P → P) (he : ∀ n p, le (e n p) p) (p0 : P) :
    ∀ n k, le (seq e p0 (n + k)) (seq e p0 n)
  | _, 0 => refl _
  | n, k + 1 => trans (he _ _) (desc_le e he p0 n k)

/-- the generic filter: conditions above some element of the sequence -/
def G (e : Nat → P → P) (p0 : P) (q : P) : Prop := ∃ n, le (seq e p0 n) q

include refl in
theorem meets (D : Nat → P → Prop) (e : Nat → P → P) (hD : ∀ n p, D n (e n p)) (p0 : P) (n : Nat) :
    ∃ q, D n q ∧ G le e p0 q := ⟨seq e p0 (n + 1), hD n _, n + 1, refl _⟩

include refl trans in
/-- G is a filter: upward closed and any two members have a common lower member in G -/
theorem filter_directed (e : Nat → P → P) (he : ∀ n p, le (e n p) p) (p0 : P) {q r : P}
    (hq : G le e p0 q) (hr : G le e p0 r) : ∃ s, G le e p0 s ∧ le s q ∧ le s r :=
  match hq, hr with
  | ⟨n, hn⟩, ⟨m, hm⟩ => ⟨seq e p0 (n + m), ⟨n + m, refl _⟩,
      trans (desc_le le refl trans e he p0 n m) hn,
      trans (by rw [Nat.add_comm]; exact desc_le le refl trans e he p0 m n) hm⟩

include trans in
theorem filter_up (e : Nat → P → P) (p0 : P) {q r : P} (hq : G le e p0 q) (h : le q r) : G le e p0 r :=
  match hq with
  | ⟨n, hn⟩ => ⟨n, trans hn h⟩

end MA

end Found

#print axioms Found.MA.desc_le
#print axioms Found.MA.meets
#print axioms Found.MA.filter_directed
#print axioms Found.MA.filter_up
#print axioms Found.MA.descending
