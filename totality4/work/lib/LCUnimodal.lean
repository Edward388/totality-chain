/-
  lib/LCUnimodal.lean — T46 shared library (G1005–G1006): unimodality.

  Positive log-concave sequences in an ordered commutative ring (YMChain.ORing):
    lc_noninc_from   a_{m+1} ≤ a_m ⇒ a_{m+n+1} ≤ a_{m+n} for all n   (nonincreasing after a descent)
    lc_nondec_before a_m ≤ a_{m+1}, n ≤ m ⇒ a_n ≤ a_{n+1}            (nondecreasing before an ascent)
  Binomial rows in Nat:
    C_le_succ        2j+1 ≤ n ⇒ C(n,j) ≤ C(n,j+1)
    C_succ_le        n ≤ 2j+1 ⇒ C(n,j+1) ≤ C(n,j)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.LCMore
import lib.CentralBinom

namespace LibLCUnimodal
open DetChain LibRing YMChain LibLCMore

section ORing
variable {R : Type} (K : CRing R) (O : ORing K) (a : Nat → R) (hpos : ∀ n, Pos K O (a n))
  (hlc : ∀ n, O.le (K.mul (a n) (a (n + 2))) (K.mul (a (n + 1)) (a (n + 1))))

include hpos hlc in
theorem lc_noninc_from (m : Nat) (h : O.le (a (m + 1)) (a m)) : ∀ n, O.le (a (m + n + 1)) (a (m + n)) :=
  lc_noninc K O (fun n => a (m + n)) (fun n => hpos (m + n)) (fun n => hlc (m + n)) h

include hpos hlc in
theorem lc_nondec_before (m : Nat) (h : O.le (a m) (a (m + 1))) (n : Nat) (hn : n ≤ m) :
    O.le (a n) (a (n + 1)) := by
  have r := lc_ratio K O a hpos hlc n m hn
  have h1 : O.le (K.mul (a m) (a n)) (K.mul (a (m + 1)) (a n)) := O.mul_le_mul_right _ _ _ h (hpos n).1
  rw [K.mul_comm (a m) (a n), K.mul_comm (a (m + 1)) (a n)] at h1
  have h2 := O.le_trans _ _ _ h1 r
  exact O.pos_cancel _ _ _ (hpos m).1 (hpos m).2 h2

end ORing

section NatBinom
open LibBinom LibCentralBinom

theorem le_cancel_add_right : ∀ (k : Nat) {x y : Nat}, x + k ≤ y + k → x ≤ y
  | 0, _, _, h => h
  | k + 1, _, _, h => le_cancel_add_right k (Nat.le_of_succ_le_succ h)

theorem key (n j : Nat) : (j + 1) * C n (j + 1) + (j + 1) * C n j = (n + 1) * C n j := by
  rw [Nat.mul_comm (j + 1) (C n (j + 1)), Nat.mul_comm (j + 1) (C n j)]
  exact absorb_sub n j

/-- Binomial rows increase up to the middle: 2j+1 ≤ n ⇒ C(n,j) ≤ C(n,j+1). -/
theorem C_le_succ (n j : Nat) (h : 2 * j + 1 ≤ n) : C n j ≤ C n (j + 1) := by
  have h' : (j + 1) + (j + 1) ≤ n + 1 := by
    rw [show (j + 1) + (j + 1) = (2 * j + 1) + 1 by lib_nat]; exact Nat.succ_le_succ h
  have m := Nat.mul_le_mul_right (C n j) h'
  rw [show ((j + 1) + (j + 1)) * C n j = (j + 1) * C n j + (j + 1) * C n j by lib_nat, ← key n j] at m
  exact Nat.le_of_mul_le_mul_left (le_cancel_add_right _ m) (Nat.succ_pos j)

/-- Binomial rows decrease after the middle: n ≤ 2j+1 ⇒ C(n,j+1) ≤ C(n,j). -/
theorem C_succ_le (n j : Nat) (h : n ≤ 2 * j + 1) : C n (j + 1) ≤ C n j := by
  have h' : n + 1 ≤ (j + 1) + (j + 1) := by
    rw [show (j + 1) + (j + 1) = (2 * j + 1) + 1 by lib_nat]; exact Nat.succ_le_succ h
  have m := Nat.mul_le_mul_right (C n j) h'
  rw [show ((j + 1) + (j + 1)) * C n j = (j + 1) * C n j + (j + 1) * C n j by lib_nat, ← key n j] at m
  exact Nat.le_of_mul_le_mul_left (le_cancel_add_right _ m) (Nat.succ_pos j)

end NatBinom

end LibLCUnimodal

#print axioms LibLCUnimodal.lc_noninc_from
#print axioms LibLCUnimodal.lc_nondec_before
#print axioms LibLCUnimodal.le_cancel_add_right
#print axioms LibLCUnimodal.C_le_succ
#print axioms LibLCUnimodal.C_succ_le

#print axioms LibLCUnimodal.key
