/-
  T190 (Lindström), part 4. found/Lin4 — abstract logics extending
  first-order logic (with equality as the relation symbol 0 of "normal"
  structures): sentences with a finite vocabulary (a list of relation
  symbols) whose truth only depends on these symbols, invariant under
  isomorphism, containing the first-order sentences, closed under ¬, ∧,
  relativization to a unary symbol and renaming of symbols, with
  compactness and the downward Löwenheim–Skolem property (countable models).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Lin3
import found.NbgZ4

namespace Found

namespace Lind

open FO FOCT NBGc

/-- normal structures: symbol 0 is equality -/
def Normal {A : Type} (R : Nat → List A → Prop) : Prop := ∀ x y : A, R 0 [x, y] ↔ x = y

/-- the substructure on the elements satisfying the unary symbol P -/
def Rsub {A : Type} (R : Nat → List A → Prop) (P : Nat) : Nat → List {a : A // R P [a]} → Prop :=
  fun r l => R r (lmap Subtype.val l)

/-- countable: a surjection from ℕ -/
def Cnt (A : Type) : Prop := ∃ e : Nat → A, ∀ a, ∃ k, e k = a

/-- the symbols (with arities) of a formula -/
def symsF : Fm → List (Nat × Nat)
  | .atom r l => [(r, lenN l)]
  | .bot => []
  | .conj a b => symsF a ++ symsF b
  | .disj a b => symsF a ++ symsF b
  | .imp a b => symsF a ++ symsF b
  | .all a => symsF a
  | .ex a => symsF a

/-- R and R' agree on the symbols of a vocabulary -/
def Agree {A : Type} (τ : List (Nat × Nat)) (R R' : Nat → List A → Prop) : Prop :=
  ∀ r l, (r, lenB l) ∈ τ → (R r l ↔ R' r l)

structure ALogic where
  Sen : Type
  sat : {A : Type} → (Nat → List A → Prop) → Sen → Prop
  voc : Sen → List (Nat × Nat)
  dep : ∀ (s : Sen) {A : Type} (R R' : Nat → List A → Prop), Agree (voc s) R R' → (sat R s ↔ sat R' s)
  iso : ∀ (s : Sen) {A B : Type} (RA : Nat → List A → Prop) (RB : Nat → List B → Prop), Iso RA RB → sat RA s → sat RB s
  fo : ∀ φ : Fm, ∃ s : Sen, (∀ p, p ∈ voc s → p ∈ symsF φ) ∧
    ∀ {A : Type} (R : Nat → List A → Prop) (v : Nat → A), FV 0 φ → (sat R s ↔ Sat R φ v)
  neg : ∀ s : Sen, ∃ t : Sen, (∀ p, p ∈ voc t → p ∈ voc s) ∧ ∀ {A : Type} (R : Nat → List A → Prop), sat R t ↔ ¬ sat R s
  conj : ∀ s t : Sen, ∃ u : Sen, (∀ p, p ∈ voc u → p ∈ voc s ∨ p ∈ voc t) ∧
    ∀ {A : Type} (R : Nat → List A → Prop), sat R u ↔ sat R s ∧ sat R t
  rel : ∀ (s : Sen) (P : Nat), ∃ t : Sen, (∀ p, p ∈ voc t → p ∈ voc s ∨ p = (P, 1)) ∧
    ∀ {A : Type} (R : Nat → List A → Prop), (∃ a, R P [a]) → (sat R t ↔ sat (Rsub R P) s)
  ren : ∀ (s : Sen) (σ : Nat → Nat), ∃ t : Sen, (∀ p, p ∈ voc t → ∃ q, q ∈ voc s ∧ p = (σ q.1, q.2)) ∧
    ∀ {A : Type} (R : Nat → List A → Prop), sat R t ↔ sat (fun r l => R (σ r) l) s
  compact : ∀ T : Sen → Prop, (∀ L : List Sen, (∀ s, s ∈ L → T s) →
      ∃ (A : Type) (R : Nat → List A → Prop), Normal R ∧ Nonempty A ∧ ∀ s, s ∈ L → sat R s) →
    ∃ (A : Type) (R : Nat → List A → Prop), Normal R ∧ Nonempty A ∧ ∀ s, T s → sat R s
  ls : ∀ (s : Sen) {A : Type} (R : Nat → List A → Prop), Normal R → Nonempty A → sat R s →
    ∃ (C : Type) (RC : Nat → List C → Prop), Normal RC ∧ Nonempty C ∧ Cnt C ∧ sat RC s

/-- a class of normal structures closed under n-equivalence is defined by a disjunction of Hintikka sentences -/
theorem closed_defN (K : CP.Classical') (τ : List (Nat × Nat)) (n : Nat)
    (Q : (A : Type) → (Nat → List A → Prop) → Prop)
    (cl : ∀ (A B : Type) (RA : Nat → List A → Prop) (RB : Nat → List B → Prop) (v : Nat → A) (w : Nat → B),
      Normal RA → Normal RB → EQ RA RB τ n 0 v w → Q A RA → Q B RB) :
    ∃ φ, (∀ χ, χ ∈ φ → χ ∈ H τ n 0) ∧ ∀ (A : Type) (RA : Nat → List A → Prop) (v : Nat → A), Normal RA →
      (Q A RA ↔ Sat RA (disjL φ) v) :=
  ⟨filt K (fun χ => ∃ (A : Type) (RA : Nat → List A → Prop) (v : Nat → A), Normal RA ∧ Q A RA ∧ Sat RA χ v) (H τ n 0),
   fun χ m => (filt_spec K _ _ χ m).1,
   fun A RA v hn => ⟨fun q => match (hint τ K n 0).1 RA v with
      | ⟨χ, hχ, s⟩ => (sat_disjL RA _ v).2 ⟨χ, filt_mem K _ _ χ hχ ⟨A, RA, v, hn, q, s⟩, s⟩,
    fun s => match (sat_disjL RA _ v).1 s with
      | ⟨χ, m, sχ⟩ => match filt_spec K _ _ χ m with
        | ⟨hχ, A', RA', v', hn', q', s'⟩ => cl A' A RA' RA v' v hn' hn ((hint τ K n 0).2 χ hχ RA' RA v' v s' sχ) q'⟩⟩

end Lind

end Found

#print axioms Found.Lind.closed_defN
