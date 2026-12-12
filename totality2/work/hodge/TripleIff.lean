/-
  hodge/TripleIff.lean — T41 cycle 866 (goal G575): the Triple criterion. For m = 2h and 0 < a < h, the character
  [a, h + a, 2h − 2a] is decomposable exactly when 2a = h: then 2h − 2a = h and the split is {h} ⊔ {a, h + a}
  (m/2 and a complementary pair). Otherwise no entry is m/2 and IndecTriple gives indecomposability.

  Lean 4 core plus hodge/IndecTriple (indec3_eq, indec_triple), hodge/PairBal (pair_bal), hodge/GcdHand
  (half_bal_even), hodge/HalfIndecIff (false_and').
-/
import hodge.HalfIndecIff

namespace TripleIff
open Indecomp IndecTriple PairBal GcdHand HalfIndecIff

theorem triple_dec (h0 a : Nat) (ha : 0 < a) (h2 : a + a = h0 + 1) :
    indec ((h0 + 1) + (h0 + 1)) [a, (h0 + 1) + a, (h0 + 1)] = false := by
  have s1 : bal ((h0 + 1) + (h0 + 1)) [h0 + 1] = true := half_bal_even (h0 + 1) (Nat.succ_pos h0)
  have p1 : bal ((h0 + 1) + (h0 + 1)) [a, (h0 + 1) + a] = true :=
    pair_bal (h0 + 1 + h0) a (h0 + 1 + a) (by rw [show a + (h0 + 1 + a) = (a + a) + (h0 + 1) by lib_nat, h2]; lib_nat)
      ha (Nat.lt_of_lt_of_le ha (Nat.le_add_left a _))
  rw [indec3_eq, s1, p1, show (!(true && true)) = false from rfl, false_and']
  rw [and_false', and_false']
  rfl

end TripleIff

#print axioms TripleIff.triple_dec
