/-
  lib/DivisorsDist.lean — T46 shared library, cycle 182: the divisor list has no duplicates.

    cnt_append1      cnt x (l ++ [a]) = cnt x l + [x = a]
    divs_cnt         ∀ x, cnt x (divsUpTo n k) ≤ 1     (the appended element k+1 exceeds all earlier elements (≤ k))
    divs_dist        LibPoly.Dist (divs n)              (via DistBridge)
  So when Σ_{d ∣ n} is written as a sum over divs n, it can be exchanged with other duplicate-free lists via LibCharOrth.sum_dist_eq etc.
  Lean 4 core only, no axioms.
-/
import lib.Divisors
import lib.DistBridge

namespace LibDivsDist
open LibBoolNat LibDivs LibISort

theorem cnt_append (x : Nat) : ∀ l m : List Nat, cnt x (l ++ m) = cnt x l + cnt x m
  | [], m => by show cnt x m = 0 + cnt x m; rw [Nat.zero_add]
  | a :: l, m => by
    show cond (Nat.beq x a) 1 0 + cnt x (l ++ m) = cond (Nat.beq x a) 1 0 + cnt x l + cnt x m
    rw [cnt_append x l m, Nat.add_assoc]

theorem cnt_zero_of_gt (x : Nat) : ∀ (n k : Nat), k < x → cnt x (divsUpTo n k) = 0
  | _, 0, _ => rfl
  | n, k + 1, h => by
    show cnt x (divsUpTo n k ++ cond (Nat.beq (LibVal.qr (k + 1) n).2 0) [k + 1] []) = 0
    rw [cnt_append, cnt_zero_of_gt x n k (Nat.lt_trans (Nat.lt_succ_self k) h)]
    cases Nat.beq (LibVal.qr (k + 1) n).2 0
    · rfl
    · show 0 + (cond (Nat.beq x (k + 1)) 1 0 + 0) = 0
      rw [ne_beq (fun e => Nat.lt_irrefl _ (e ▸ h))]; rfl

theorem divs_cnt (n x : Nat) : ∀ k, cnt x (divsUpTo n k) ≤ 1
  | 0 => Nat.zero_le 1
  | k + 1 => by
    show cnt x (divsUpTo n k ++ cond (Nat.beq (LibVal.qr (k + 1) n).2 0) [k + 1] []) ≤ 1
    rw [cnt_append]
    cases Nat.beq (LibVal.qr (k + 1) n).2 0
    · show cnt x (divsUpTo n k) + 0 ≤ 1; rw [Nat.add_zero]; exact divs_cnt n x k
    · show cnt x (divsUpTo n k) + (cond (Nat.beq x (k + 1)) 1 0 + 0) ≤ 1
      cases hb : Nat.beq x (k + 1)
      · show cnt x (divsUpTo n k) + (0 + 0) ≤ 1; exact divs_cnt n x k
      · rw [beq_eq hb, cnt_zero_of_gt (k + 1) n k (Nat.lt_succ_self k)]; exact Nat.le_refl _

theorem divs_dist (n : Nat) : LibPoly.Dist (divs n) :=
  LibDist.atmost_dist _ (fun z => by rw [← LibDistBridge.cnt_eq]; exact divs_cnt n z n)

end LibDivsDist

#print axioms LibDivsDist.divs_cnt
#print axioms LibDivsDist.divs_dist

#print axioms LibDivsDist.cnt_append
#print axioms LibDivsDist.cnt_zero_of_gt
