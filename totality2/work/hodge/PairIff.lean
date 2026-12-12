/-
  hodge/PairIff.lean — T41 cycle 710 (goal G423): a two-element character is balanced exactly when it is a
  complementary pair, for every m ≥ 2.

  Lean 4 core plus hodge/PairBal (pair_bal), hodge/APPairIrrGen (gcd_one), hodge/TwistBal (all_fr_elim),
  hodge/ModHand (mod_lt'), lib/Semi (lib_nat).
    dbl_inj    a + a = b + b ⇒ a = b
    pair_iff   0 < x, y < m:  [x, y] balanced  ⇔  x + y = m
  So the length-2 Hodge classes on X^1 are exactly Shioda's pair classes (t = 1 alone decides).
-/
import hodge.PairBal

namespace PairIff
open FTAChain Indecomp HalfGeneral APPairGen TwistBal BalAppend PairBal ModHand

theorem dbl_inj : ∀ a b : Nat, a + a = b + b → a = b
  | 0, 0, _ => rfl
  | 0, b + 1, h => by
    have e : b + 1 + (b + 1) = (b + b + 1) + 1 := by lib_nat
    rw [e] at h; exact Nat.noConfusion h
  | a + 1, 0, h => by
    have e : a + 1 + (a + 1) = (a + a + 1) + 1 := by lib_nat
    rw [e] at h; exact Nat.noConfusion h
  | a + 1, b + 1, h => by
    have e1 : a + 1 + (a + 1) = (a + a + 1) + 1 := by lib_nat
    have e2 : b + 1 + (b + 1) = (b + b + 1) + 1 := by lib_nat
    rw [e1, e2] at h
    rw [dbl_inj a b (Nat.succ.inj (Nat.succ.inj h))]

theorem pair_iff (n x y : Nat) (hx0 : 0 < x) (hy0 : 0 < y) (hx : x < n + 2) (hy : y < n + 2) :
    bal (n + 2) [x, y] = true ↔ x + y = n + 2 := by
  constructor
  · intro hb
    unfold bal FermatPrime.units at hb
    have h1 := all_fr_elim _ _ (n + 2) hb 1 (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.le_add_left 2 n))
      (by show Nat.beq (Nat.gcd 1 (n + 2)) 1 = true; rw [APPairIrrGen.gcd_one]; rfl)
    have e := Nat.eq_of_beq_eq_true h1
    have e' : (1 * x) % (n + 2) + ((1 * y) % (n + 2) + 0) + ((1 * x) % (n + 2) + ((1 * y) % (n + 2) + 0))
        = 2 * (n + 2) := e
    rw [Nat.one_mul, Nat.one_mul, mod_lt' x _ hx, mod_lt' y _ hy] at e'
    have e2 : x + (y + 0) + (x + (y + 0)) = (x + y) + (x + y) := by lib_nat
    have e3 : 2 * (n + 2) = (n + 2) + (n + 2) := by lib_nat
    rw [e2, e3] at e'
    exact dbl_inj _ _ e'
  · intro h
    exact pair_bal (n + 1) x y h hx0 hy0

end PairIff

#print axioms PairIff.dbl_inj
#print axioms PairIff.pair_iff
