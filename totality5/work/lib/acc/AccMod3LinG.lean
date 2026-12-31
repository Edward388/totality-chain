/-
  lib/acc/AccMod3LinG.lean — T46 shared library, P vs NP cell 5' (round 697). **Gate-count form of mod3_lin.** With r
  small MOD_3 gates of fan-in at most s (so wires <= r s, wires3_le) and large gates generated mod 3 by k position
  lists: n^2 <= 4 M s^2 r + 2 M n, M = 28 (k + 2) (mod3_gates). Compare AccFamRank.fam_rank (cost 2^rank).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMod3Lin
namespace LibAccMod3LinG
set_option autoImplicit false
open LibAccB2Forms (bit1)
open LibAccEisRun (cnt)
open LibAccTop6W (nd)
open LibAccMod3Lin (G3 xor3 wires3 Gen3 mod3_lin)

theorem wires3_le (s : Nat) : ∀ C : List G3, (∀ g, g ∈ C → g.1.length ≤ s) → wires3 C ≤ C.length * s
  | [], _ => Nat.zero_le _
  | g :: C, h => by
    show g.1.length + wires3 C ≤ (C.length + 1) * s
    rw [Nat.succ_mul, Nat.add_comm (C.length * s)]
    exact Nat.add_le_add (h g (List.Mem.head _)) (wires3_le s C (fun g' hg' => h g' (List.Mem.tail _ hg')))

/-- **n^2 <= 4 M s^2 r + 2 M n with r = |Cs| small gates of fan-in <= s and M = 28 (k + 2).** -/
theorem mod3_gates (n s k : Nat) (Q : Nat → List Nat) (Cs Cb : List G3)
    (hC : ∀ x : List Bool, x.length = n → xor3 x (Cs ++ Cb) = bit1 (cnt x))
    (hS : ∀ g, g ∈ Cs → nd g.1) (hD : ∀ g, g ∈ Cs → g.1.length ≤ s) (hG : Gen3 n k Q Cb) :
    n * n ≤ 4 * (28 * (k + 1 + 1)) * (s * s * Cs.length) + 2 * (28 * (k + 1 + 1)) * n := by
  have h := mod3_lin n s k Q Cs Cb hC hS hD hG
  refine Nat.le_trans h (Nat.add_le_add_right (Nat.mul_le_mul_left _ ?_) _)
  have := Nat.mul_le_mul_left s (wires3_le s Cs hD)
  refine Nat.le_trans this (Nat.le_of_eq ?_)
  generalize Cs.length = r; lib_nat

end LibAccMod3LinG

#print axioms LibAccMod3LinG.wires3_le
#print axioms LibAccMod3LinG.mod3_gates
