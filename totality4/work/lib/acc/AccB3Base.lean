/-
  lib/acc/AccB3Base.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, groundwork for B3 of window 5): the
  degree / norm recursion of the small-depth folding (AccFold2 DNu2) followed in log scale. With l an upper bound for
  depth N (the ceiling of log2 of the norm), one folding step with layer bounds (E, B) gives
    D' ≤ D · (2l + 3)^2 · E,      depth N' ≤ l + (2l + 3)^2 · D · depth (5B),
  a recursion DLu in (D, l) alone, with no norm left in it.
    depth_two        depth (2N) ≤ depth N + 1
    sqD_le           sqD N ≤ (2l + 3)^2 when depth N ≤ l
    depth_stepA      depth (N (5B)^m) ≤ depth N + m depth (5B) for every m
    DLu, dlu_le      DNu2 is bounded by DLu: degree ≤, depth of the norm ≤
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMaskBridge

namespace LibAccB3Base
open LibAccAmpDepth LibAccFold2 LibAccDepthLog LibAccDepthBd LibAccDNBound LibAccDepthSeed LibAccSeedPrefix

theorem depth_two (N : Nat) : depth (2 * N) ≤ depth N + 1 := by
  apply depth_min
  show 2 * N < 2 ^ depth N * 2
  have h := depth_spec N
  have e : 2 ^ depth N * 2 = 2 * 2 ^ depth N := Nat.mul_comm _ _
  rw [e]
  generalize 2 ^ depth N = Q at h ⊢
  have e2 : 2 * Q = Q + Q := by lib_nat
  have e3 : 2 * N = N + N := by lib_nat
  rw [e2, e3]; exact Nat.add_lt_add h h

theorem sqD_le (N l : Nat) (h : depth N ≤ l) : sqD N ≤ (2 * l + 3) * (2 * l + 3) := by
  have h1 : 2 * depth (2 * N) + 1 ≤ 2 * l + 3 := by
    have h2 : depth (2 * N) ≤ l + 1 := Nat.le_trans (depth_two N) (Nat.add_le_add_right h 1)
    have e : 2 * l + 3 = 2 * (l + 1) + 1 := by lib_nat
    rw [e]; exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 h2) 1
  exact Nat.mul_le_mul h1 h1

theorem depth_stepA (N B m : Nat) : depth (N * (5 * B) ^ m) ≤ depth N + m * depth (5 * B) := by
  match m with
  | 0 => show depth (N * 1) ≤ depth N + 0 * depth (5 * B); rw [Nat.mul_one, Nat.zero_mul]; exact Nat.le_refl _
  | m + 1 => exact Nat.le_trans (depth_mul _ _) (Nat.add_le_add_left (depth_pow _ _) _)

/-- the log-scale recursion: degree and a bound for depth of the norm. -/
def DLu : List Lay → List (Nat × Nat) → Nat → Nat → Nat × Nat
  | [], _, D, l => (D, l)
  | _ :: T, Bd, D, l =>
    DLu T (tlB Bd) (D * ((2 * l + 3) * (2 * l + 3) * (hdB Bd).1))
      (l + (2 * l + 3) * (2 * l + 3) * D * depth (5 * (hdB Bd).2))

/-- **DNu2 in log scale:** the degree stays below DLu.1 and depth of the norm below DLu.2. -/
theorem dlu_le : ∀ (T : List Lay) (Bd : List (Nat × Nat)) (D N D' l : Nat), D ≤ D' → depth N ≤ l →
    (DNu2 T Bd D N).1 ≤ (DLu T Bd D' l).1 ∧ depth (DNu2 T Bd D N).2 ≤ (DLu T Bd D' l).2
  | [], _, _, _, _, _, hD, hN => ⟨hD, hN⟩
  | _ :: T, Bd, D, N, D', l, hD, hN => by
    have hs := sqD_le N l hN
    refine dlu_le T (tlB Bd) _ _ _ _ ?_ ?_
    · exact Nat.mul_le_mul hD (Nat.mul_le_mul_right _ hs)
    · refine Nat.le_trans (depth_stepA N (hdB Bd).2 (sqD N * D)) (Nat.add_le_add hN ?_)
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hs hD)

end LibAccB3Base

#print axioms LibAccB3Base.depth_two
#print axioms LibAccB3Base.sqD_le
#print axioms LibAccB3Base.depth_stepA
#print axioms LibAccB3Base.dlu_le
