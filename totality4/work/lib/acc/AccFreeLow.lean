/-
  lib/acc/AccFreeLow.lean — T46 shared library (P vs NP cell 5' round 1739, lower bound on the free blocks).
  From LibAccFreeBlk.free_blocks, nb (T + 1) <= |R| (T + 1)^2 + K s^2: if the sharing term is at most half the left
  side (2 K s^2 <= nb (T + 1)), then nb <= 2 |R| (T + 1) (free_low), i.e. the greedy free set keeps at least
  nb / (2 (T + 1)) blocks. With s = f^D, T + 1 = 4 K s^2 / nb this is the n_b^2 / (8 K f^{2D}) count of round 1735.
    add_cancel, half_le, free_low, free_blocks_low
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFreeBlk

namespace LibAccFreeLow
set_option autoImplicit false

theorem add_cancel (a b : Nat) : ∀ k, a + k ≤ b + k → a ≤ b
  | 0, h => h
  | k + 1, h => add_cancel a b k (Nat.le_of_succ_le_succ h)

/-- a <= b + c and 2 c <= a give a <= 2 b. -/
theorem half_le (a b c : Nat) (h1 : a ≤ b + c) (h2 : 2 * c ≤ a) : a ≤ 2 * b := by
  have s : 2 * a ≤ 2 * b + 2 * c := by
    rw [← Nat.left_distrib]; exact Nat.mul_le_mul_left 2 h1
  have t : a + a ≤ 2 * b + a := by
    rw [← Nat.two_mul]; exact Nat.le_trans s (Nat.add_le_add_left h2 _)
  exact add_cancel a (2 * b) a t

/-- **free_low**: n (T+1) <= r (T+1)^2 + q with 2 q <= n (T+1) gives n <= 2 r (T+1). -/
theorem free_low (n r T q : Nat) (h : n * (T + 1) ≤ r * (T + 1) * (T + 1) + q) (hq : 2 * q ≤ n * (T + 1)) :
    n ≤ 2 * r * (T + 1) := by
  have a := half_le (n * (T + 1)) (r * (T + 1) * (T + 1)) q h hq
  have e : 2 * (r * (T + 1) * (T + 1)) = 2 * r * (T + 1) * (T + 1) :=
    (LibAccNorHit.mul_assoc' 2 (r * (T + 1)) (T + 1)).trans (congrArg (· * (T + 1)) (LibAccNorHit.mul_assoc' 2 r (T + 1)))
  exact Nat.le_of_mul_le_mul_right (e ▸ a) (Nat.succ_pos T)

/-- **free_blocks_low**: the greedy free blocks keep nb <= 2 |R| (T + 1) when 2 K f^{2D} <= nb (T + 1). -/
theorem free_blocks_low (G B nb f K T : Nat) (hGN : G ≤ B * nb) (L : List LibAccDepGen.Lay)
    (hf : LibAccDepSize.fanOK (B * nb) f L)
    (hq : 2 * (K * (f ^ L.length * f ^ L.length)) ≤ nb * (T + 1)) :
    nb ≤ 2 * (LibAccSmallLayer.chosenL (LibAccDepSupB.supDL G L B K) nb T nb).length * (T + 1) :=
  free_low nb _ T _ (LibAccFreeBlk.free_blocks G B nb f K T hGN L hf) hq

end LibAccFreeLow

#print axioms LibAccFreeLow.add_cancel
#print axioms LibAccFreeLow.half_le
#print axioms LibAccFreeLow.free_low
#print axioms LibAccFreeLow.free_blocks_low
