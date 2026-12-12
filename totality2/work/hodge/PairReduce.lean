/-
  hodge/PairReduce.lean — T41 cycle 713 (goal G426): pair reduction is exact and the one-element characters are
  exactly {m/2}, for every m.

  Lean 4 core plus hodge/PairIff, hodge/GcdHand (half_bal_even), hodge/ModHand (mod_lt'), lib/Semi (lib_nat).
    pair_reduce  x + y = m, 0 < x, y:  [x, y] ++ B balanced ⇔ B balanced
    single_iff   0 < x < m:  [x] balanced ⇔ x + x = m
  With HalfIff and BalAppend: stripping complementary pairs and m/2 from a character never changes whether it is Hodge.
-/
import hodge.PairIff

namespace PairReduce
open FTAChain Indecomp HalfGeneral APPairGen TwistBal BalAppend PairBal PairIff ModHand GcdHand

theorem pair_reduce (m' x y : Nat) (hxy : x + y = m' + 1) (hx0 : 0 < x) (hy0 : 0 < y) (B : List Nat) :
    bal (m' + 1) ([x, y] ++ B) = true ↔ bal (m' + 1) B = true :=
  ⟨bal_cancel _ _ _ (pair_bal m' x y hxy hx0 hy0), bal_append _ _ _ (pair_bal m' x y hxy hx0 hy0)⟩

theorem single_iff (n x : Nat) (hx0 : 0 < x) (hx : x < n + 2) :
    bal (n + 2) [x] = true ↔ x + x = n + 2 := by
  constructor
  · intro hb
    unfold bal FermatPrime.units at hb
    have h1 := all_fr_elim _ _ (n + 2) hb 1 (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.le_add_left 2 n))
      (by show Nat.beq (Nat.gcd 1 (n + 2)) 1 = true; rw [APPairIrrGen.gcd_one]; rfl)
    have e := Nat.eq_of_beq_eq_true h1
    have e' : (1 * x) % (n + 2) + 0 + ((1 * x) % (n + 2) + 0) = 1 * (n + 2) := e
    rw [Nat.one_mul, Nat.one_mul, mod_lt' x _ hx, Nat.add_zero] at e'
    exact e'
  · intro h
    rw [← h]
    exact half_bal_even x hx0

end PairReduce

#print axioms PairReduce.pair_reduce
#print axioms PairReduce.single_iff
