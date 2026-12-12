/-
  hodge/PairCancel.lean — T41 cycle 153: cancelling a Hodge block, every m, every dimension.

  Lean 4 core plus hodge/HodgeIff (lsumL_append, pair_hodge).
    cancel_right   a ++ b Hodge and b Hodge  ⇒  a Hodge
    cancel_left    b ++ a Hodge and b Hodge  ⇒  a Hodge
    pair_cancel    a ++ [b, m − b] Hodge (t·b ≢ 0 for every unit t)  ⇒  a Hodge
  Reading: an open character that contains a complementary pair reduces to a Hodge character two
  dimensions lower; with hodge_append the reduction is reversible, so open cases are pair-free up to a
  smaller open case.
-/
import hodge.HodgeIff

namespace PairCancel
open FTAChain FrobChain QRChain ESChain FermatPrime FermatFull HodgeChain HodgeIff

theorem cancel_right (m : Nat) (a b : List Nat) (hab : HodgeList m (a ++ b)) (hb : HodgeList m b) :
    HodgeList m a := by
  intro t ht
  have e := hab t ht
  rw [lsumL_append, lsumL_append, hb t ht] at e
  exact QRChain.add_right_cancel' _ _ _ e

theorem cancel_left (m : Nat) (a b : List Nat) (hab : HodgeList m (b ++ a)) (hb : HodgeList m b) :
    HodgeList m a := by
  intro t ht
  have e := hab t ht
  rw [lsumL_append, lsumL_append, hb t ht] at e
  exact QRChain.add_left_cancel' _ _ _ e

/-- **Removing a complementary pair keeps the Hodge condition.** -/
theorem pair_cancel (m' b : Nat) (a : List Nat) (hb : b ≤ m' + 1)
    (hnz : ∀ t, t ∈ FermatPrime.units (m' + 1) → rem (m' + 1) (t * b) ≠ 0)
    (h : HodgeList (m' + 1) (a ++ [b, m' + 1 - b])) : HodgeList (m' + 1) a :=
  cancel_right (m' + 1) a _ h (pair_hodge m' b hb hnz)

end PairCancel

#print axioms PairCancel.cancel_right
#print axioms PairCancel.cancel_left
#print axioms PairCancel.pair_cancel
