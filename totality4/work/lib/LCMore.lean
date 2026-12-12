/-
  lib/LCMore.lean — T46 shared library (G988–G990): more on positive log-concave sequences (YMChain.ORing).

    lc_ratio       n ≤ m ⇒ a_n a_{m+1} ≤ a_{n+1} a_m              (cross-multiplied decreasing ratios)
    lc_noninc      a_1 ≤ a_0 ⇒ a_{n+1} ≤ a_n for all n
    lc_pow         a positive log-concave ⇒ (a_n^k) positive log-concave
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.LCHeat

namespace LibLCMore
open DetChain LibRing YMChain LibLCSpread LibLCHeat LibMacMahon

variable {R : Type} (K : CRing R) (O : ORing K) (a : Nat → R) (hpos : ∀ n, Pos K O (a n))
  (hlc : ∀ n, O.le (K.mul (a n) (a (n + 2))) (K.mul (a (n + 1)) (a (n + 1))))

include hpos hlc in
theorem lc_ratio (n m : Nat) (h : n ≤ m) : O.le (K.mul (a n) (a (m + 1))) (K.mul (a (n + 1)) (a m)) := by
  obtain ⟨w, rfl⟩ := exists_add h
  cases w with
  | zero => rw [show n + 0 = n from rfl, K.mul_comm]; exact O.le_refl _
  | succ d =>
    have h2 := lc_spread K O a hpos hlc n d
    rw [show n + (d + 1) + 1 = n + d + 2 by lib_nat, show n + (d + 1) = n + d + 1 by lib_nat]
    exact h2

include hpos hlc in
theorem lc_noninc (h01 : O.le (a 1) (a 0)) : ∀ n, O.le (a (n + 1)) (a n)
  | 0 => h01
  | n + 1 => by
    have ih := lc_noninc h01 n
    have l := hlc n
    have h2 : O.le (K.mul (a (n + 1)) (a (n + 1))) (K.mul (a n) (a (n + 1))) := O.mul_le_mul_right _ _ _ ih (hpos _).1
    have h3 := O.le_trans _ _ _ l h2
    rw [K.mul_comm (a n) (a (n + 2)), K.mul_comm (a n) (a (n + 1))] at h3
    exact O.pos_cancel _ _ _ (hpos n).1 (hpos n).2 h3

include hpos hlc in
theorem lc_pow : ∀ k, (∀ n, Pos K O (pw K (a n) (k + 1))) ∧
    ∀ n, O.le (K.mul (pw K (a n) (k + 1)) (pw K (a (n + 2)) (k + 1))) (K.mul (pw K (a (n + 1)) (k + 1)) (pw K (a (n + 1)) (k + 1)))
  | 0 => by
    refine ⟨fun n => ?_, fun n => ?_⟩
    · show Pos K O (K.mul K.one (a n))
      rw [show K.mul K.one (a n) = a n by lib_ring]; exact hpos n
    · show O.le (K.mul (K.mul K.one (a n)) (K.mul K.one (a (n + 2)))) (K.mul (K.mul K.one (a (n + 1))) (K.mul K.one (a (n + 1))))
      have e : ∀ m, K.mul K.one (a m) = a m := fun m => by lib_ring
      rw [e, e, e]; exact hlc n
  | k + 1 => by
    have ih := lc_pow k
    exact lc_mul_pointwise K O (fun n => pw K (a n) (k + 1)) a ih.1 ih.2 hpos hlc

end LibLCMore

#print axioms LibLCMore.lc_ratio
#print axioms LibLCMore.lc_noninc
#print axioms LibLCMore.lc_pow
