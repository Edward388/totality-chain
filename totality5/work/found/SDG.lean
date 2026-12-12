/-
  T119. found/SDG — synthetic differential geometry as a point: a ring
  coordinate R with the Kock–Lawvere condition on D = {d | d² = 0}.

  * Minimal ring conditions (only those used): 0, 1, +, ·, x + 0 = x,
    0·x = 0, x·0 = 0, 1·x = x, associativity of ·.
  * Kock–Lawvere (uniqueness half): maps D → R have at most one slope.
  * KL ⇒ not every infinitesimal is 0 (unless 0 = 1).
  * Kock's field condition (x ≠ 0 ⇒ x invertible) ⇒ every infinitesimal is
    not-not 0; with excluded middle on D this gives d = 0, hence 0 = 1:
    SDG's point lies off the classical condition — the known incompatibility
    of KL with LEM, as a condition clash on the truth-value coordinate.

  Lean 4 core only, hand-written proofs, no axioms (all conditions are hypotheses).
-/

namespace Found

namespace SDG

universe u

structure Ring where
  R : Type u
  zero : R
  one : R
  add : R → R → R
  mul : R → R → R
  add_zero : ∀ x, add x zero = x
  zero_mul : ∀ x, mul zero x = zero
  mul_zero : ∀ x, mul x zero = zero
  one_mul : ∀ x, mul one x = x
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)

variable (K : Ring.{u})

def D : Type u := {d : K.R // K.mul d d = K.zero}

def d0 : D K := ⟨K.zero, K.zero_mul _⟩

/-- Kock–Lawvere, uniqueness of slopes -/
def KLuniq : Prop :=
  ∀ (g : D K → K.R) (b b' : K.R), (∀ d : D K, g d = K.add (g (d0 K)) (K.mul b d.val)) →
    (∀ d : D K, g d = K.add (g (d0 K)) (K.mul b' d.val)) → b = b'

/-- KL ⇒ not all infinitesimals vanish, unless 0 = 1 -/
theorem kl_not_all_zero (kl : KLuniq K) (h : ∀ d : D K, d.val = K.zero) : K.zero = K.one :=
  kl (fun _ => K.zero) K.zero K.one
    (fun d => by
      show K.zero = K.add K.zero (K.mul K.zero d.val)
      rw [K.zero_mul, K.add_zero])
    (fun d => by
      show K.zero = K.add K.zero (K.mul K.one d.val)
      rw [h d, K.mul_zero, K.add_zero])

/-- Kock's field condition -/
def FieldCond : Prop := ∀ x : K.R, ¬ x = K.zero → ∃ e, K.mul e x = K.one

/-- field condition ⇒ every infinitesimal is not-not zero -/
theorem nn_zero (hf : FieldCond K) (d : D K) : ¬ ¬ d.val = K.zero :=
  fun hne => match hf d.val hne with
  | ⟨e, he⟩ => hne (by
      have : d.val = K.mul (K.mul e d.val) d.val := by rw [he, K.one_mul]
      rw [this, K.mul_assoc, d.property, K.mul_zero])

/-- the clash: KL + field condition + excluded middle on D ⇒ 0 = 1 -/
theorem kl_lem_clash (kl : KLuniq K) (hf : FieldCond K)
    (lem : ∀ d : D K, d.val = K.zero ∨ ¬ d.val = K.zero) : K.zero = K.one :=
  kl_not_all_zero K kl (fun d => (lem d).elim id (fun n => (nn_zero K hf d n).elim))

end SDG

end Found

#print axioms Found.SDG.kl_not_all_zero
#print axioms Found.SDG.nn_zero
#print axioms Found.SDG.kl_lem_clash
