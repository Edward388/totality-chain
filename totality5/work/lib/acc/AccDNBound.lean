/-
  lib/acc/AccDNBound.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, size bookkeeping of S2 (a)): closed
  upper bounds for the degree / norm recursion DNfun of the top-down folding (AccDepthBd). One folding step with layer
  bounds (E, B), B ≥ 1, and running bounds (D, N) uses j = depth (2N); with 3^j ≤ (4N + 1)^2 (AccAmpDepth) and the
  amplifier norm bound 5 · aN j B ≤ (5B)^(3^j) proved here, the step stays below
    D' ≤ D · ((4N + 1)^2 · E),   N' ≤ N · (5B)^((4N + 1)^2 · D),
  and DNfun is bounded componentwise by the recursion DNu built from these closed steps.
    cube_le, aN_le, aN_pow_le        amplifier norm
    B1, DNu, dnfun_le                 the closed recursion and the comparison
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMajFinal

namespace LibAccDNBound
open LibAccRSCount LibAccGoodSeed LibAccLucasB LibAccLayerC LibAccWirePol LibAccGatePolL LibAccGateI LibAccSubstI
  LibAccNormI LibAccDegI LibAccGateDeg LibAccGateNorm LibAccPrimeList LibAccDepthSeed LibAccDepthBd LibAccOrRS
  LibAccAndRS LibAccToLCGL LibAccLayerDeg LibAccGateRare LibAccEvalI LibAccSeedPrefix LibAccLayerNorm LibAccLayerNormP
  LibAccAmpDepth LibAccFoldI

theorem cube_le : ∀ a : Nat, 3 * (a * a) + 2 * (a * a * a) ≤ 5 * (a * a * a)
  | 0 => Nat.le_refl 0
  | a + 1 => by
    have h : (a + 1) * (a + 1) ≤ (a + 1) * (a + 1) * (a + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos a)
    have e : 5 * ((a + 1) * (a + 1) * (a + 1)) = 3 * ((a + 1) * (a + 1) * (a + 1)) + 2 * ((a + 1) * (a + 1) * (a + 1)) := by
      generalize (a + 1) * (a + 1) * (a + 1) = y; lib_nat
    rw [e]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 3 h) _

theorem cube_pow (X : Nat) : X ^ 3 = X * X * X := by
  show 1 * X * X * X = X * X * X
  rw [Nat.one_mul]

/-- **Amplifier norm:** 5 · aN j n ≤ (5n)^(3^j). -/
theorem aN_le (n : Nat) : ∀ j, 5 * aN j n ≤ (5 * n) ^ (3 ^ j)
  | 0 => by show 5 * n ≤ 1 * (5 * n); rw [Nat.one_mul]; exact Nat.le_refl _
  | j + 1 => by
    show 5 * (3 * (aN j n * aN j n) + 2 * (aN j n * aN j n * aN j n)) ≤ (5 * n) ^ (3 ^ j * 3)
    rw [pow_mul', cube_pow]
    have hX := aN_le n j
    generalize aN j n = a at hX ⊢
    generalize (5 * n) ^ (3 ^ j) = X at hX ⊢
    have h1 : 5 * (3 * (a * a) + 2 * (a * a * a)) ≤ 25 * (a * a * a) := by
      have e : 25 * (a * a * a) = 5 * (5 * (a * a * a)) := by generalize a * a * a = y; lib_nat
      rw [e]; exact Nat.mul_le_mul_left 5 (cube_le a)
    have h2 : 25 * (a * a * a) ≤ 5 * a * (5 * a) * (5 * a) := by
      have e : 5 * a * (5 * a) * (5 * a) = 25 * (a * a * a) + 100 * (a * a * a) := by lib_nat
      rw [e]; exact Nat.le_add_right _ _
    exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.mul_le_mul (Nat.mul_le_mul hX hX) hX))

theorem aN_le' (n j : Nat) : aN j n ≤ (5 * n) ^ (3 ^ j) :=
  Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide)) (aN_le n j)

theorem aN_pow_le (n j D : Nat) : aN j n ^ D ≤ (5 * n) ^ (3 ^ j * D) := by
  rw [pow_mul']; exact pow_le_base (aN_le' n j) D

/-- every norm bound in the list is at least 1. -/
def B1 : List (Nat × Nat) → Prop
  | [] => True
  | b :: Bd => 1 ≤ b.2 ∧ B1 Bd

theorem hdB_two (Bd : List (Nat × Nat)) (h : B1 Bd) : 1 ≤ (hdB Bd).2 := by
  match Bd, h with
  | [], _ => exact Nat.le_refl 1
  | _ :: _, h => exact h.1

theorem tlB_B1 (Bd : List (Nat × Nat)) (h : B1 Bd) : B1 (tlB Bd) := by
  match Bd, h with
  | [], _ => trivial
  | _ :: _, h => exact h.2

/-- the closed recursion: D' = D · ((4N + 1)^2 · E), N' = N · (5B)^((4N + 1)^2 · D). -/
def DNu : List Lay → List (Nat × Nat) → Nat → Nat → Nat × Nat
  | [], _, D, N => (D, N)
  | _ :: T, Bd, D, N =>
    DNu T (tlB Bd) (D * ((4 * N + 1) * (4 * N + 1) * (hdB Bd).1)) (N * (5 * (hdB Bd).2) ^ ((4 * N + 1) * (4 * N + 1) * D))

theorem three_depth (N : Nat) : 3 ^ depth (2 * N) ≤ (4 * N + 1) * (4 * N + 1) := by
  have e : 4 * N + 1 = 2 * (2 * N) + 1 := by lib_nat
  rw [e]; exact depth_three (2 * N)

theorem sq_mono {N N' : Nat} (h : N ≤ N') : (4 * N + 1) * (4 * N + 1) ≤ (4 * N' + 1) * (4 * N' + 1) := by
  have h1 : 4 * N + 1 ≤ 4 * N' + 1 := Nat.add_le_add_right (Nat.mul_le_mul_left 4 h) 1
  exact Nat.mul_le_mul h1 h1

/-- **DNfun stays below the closed recursion DNu.** -/
theorem dnfun_le : ∀ (T : List Lay) (Bd : List (Nat × Nat)) (D N D' N' : Nat), B1 Bd → D ≤ D' → N ≤ N' →
    (DNfun T Bd D N).1 ≤ (DNu T Bd D' N').1 ∧ (DNfun T Bd D N).2 ≤ (DNu T Bd D' N').2
  | [], _, _, _, _, _, _, hD, hN => ⟨hD, hN⟩
  | _ :: T, Bd, D, N, D', N', hB, hD, hN => by
    have hq := sq_mono hN
    have h3 := three_depth N
    have hb : 1 ≤ 5 * (hdB Bd).2 := Nat.le_trans (hdB_two Bd hB) (Nat.le_mul_of_pos_left _ (by decide))
    refine dnfun_le T (tlB Bd) _ _ _ _ (tlB_B1 Bd hB) ?_ ?_
    · exact Nat.mul_le_mul hD (Nat.mul_le_mul_right _ (Nat.le_trans h3 hq))
    · refine Nat.mul_le_mul hN (Nat.le_trans (aN_pow_le _ _ D) ?_)
      exact le_pow_mono hb (Nat.le_refl _) (Nat.mul_le_mul (Nat.le_trans h3 hq) hD)

end LibAccDNBound

#print axioms LibAccDNBound.cube_le
#print axioms LibAccDNBound.cube_pow
#print axioms LibAccDNBound.aN_le
#print axioms LibAccDNBound.aN_le'
#print axioms LibAccDNBound.aN_pow_le
#print axioms LibAccDNBound.hdB_two
#print axioms LibAccDNBound.tlB_B1
#print axioms LibAccDNBound.three_depth
#print axioms LibAccDNBound.sq_mono
#print axioms LibAccDNBound.dnfun_le
