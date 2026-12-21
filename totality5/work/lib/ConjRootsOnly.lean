/-
  lib/ConjRootsOnly.lean — T46 shared library: without zero divisors the roots of Π (x − b) are the b's, so the
  roots of the conjugate polynomial P_c are the conjugates of c:
    root_mem         Π_(b ∈ l) (a − b) = 0 ⇒ a ∈ l
    root_conjP_only  P_c(a) = 0 ⇒ ∃ j < e, a = c^(p^j)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ConjRoots

namespace LibConjRootsOnly
open DetChain LibRing LibPolyCRing LibPolyEv LibPtFactor LibPtRoots LibConjList LibConjPoly

variable {R : Type} [DecidableEq R] (K : CRing R) (k : Nat)

theorem root_mem (hK : NoZD K) (h10 : K.one ≠ K.zero) : ∀ (l : List R) (a : R), evP K a (prodLin K l) = K.zero → a ∈ l
  | [], a, h => absurd (by rw [← evP_one K a]; exact h) h10
  | b :: l, a, h => by
    have h2 : K.mul (K.add a (K.neg b)) (evP K a (prodLin K l)) = K.zero := by
      rw [← evP_linT_at K b a, ← evP_mul]; exact h
    cases hK _ _ h2 with
    | inl h3 =>
      have : a = b := by
        have e : a = K.add (K.add a (K.neg b)) b := by lib_ring
        rw [e, h3]; lib_ring
      rw [this]; exact List.Mem.head _
    | inr h3 => exact List.Mem.tail _ (root_mem hK h10 l a h3)

/-- **The roots of P_c are exactly the conjugates of c.** -/
theorem root_conjP_only (hK : NoZD K) (h10 : K.one ≠ K.zero) (c a : R) (e : Nat)
    (h : evP K a (conjP K k c e) = K.zero) : ∃ j, j < e ∧ a = pw K c ((k + 1) ^ j) :=
  LibConjRoots.mem_conjL K k e c a (root_mem K hK h10 _ a h)

end LibConjRootsOnly

#print axioms LibConjRootsOnly.root_mem
#print axioms LibConjRootsOnly.root_conjP_only
