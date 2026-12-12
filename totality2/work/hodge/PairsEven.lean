/-
  hodge/PairsEven.lean — T41 cycle 1389 (goal G819 — done): a union of complementary pairs has even length.
    pairs_even   allPairs m f l = true ⇒ |l| = 2k for some k
  (remove the first pair: len_erase twice). With OddUnbal (no balanced odd-length characters in odd degree) this is
  the length bookkeeping of the pair decompositions.

  Lean 4 core plus hodge/PairsSplit (allPairs, len_erase, andL/andR).
-/
import hodge.PairsSplit

namespace PairsEven
open PairsSplit

theorem pairs_even (m : Nat) : ∀ (f : Nat) (l : List Nat), allPairs m f l = true → ∃ k, l.length = 2 * k
  | 0, _, h => Bool.noConfusion h
  | _ + 1, [], _ => ⟨0, rfl⟩
  | f + 1, x :: l, h => by
    have h' : (l.contains (m - x) && allPairs m f (l.erase (m - x))) = true := h
    have ⟨k, hk⟩ := pairs_even m f (l.erase (m - x)) (andR h')
    have le := len_erase (m - x) l (andL h')
    refine ⟨k + 1, ?_⟩
    show l.length + 1 = 2 * (k + 1)
    rw [← le, hk]
    lib_nat

end PairsEven

#print axioms PairsEven.pairs_even
