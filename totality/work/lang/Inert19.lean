/-
  lang/Inert19 — T48/T50, cycle 665: **the ℚ(√−19) Hecke character (361a) at inert primes** (p a non-square mod 19):
    en_mod19       N ≡ (a + 10b)² (mod 19) (20N = (a + 10b)² + 19a²) is never a non-square mod 19
    cw19_zero, inert_div, factor_inert, prim_inert, cw19_even, cw19_odd    (port of Inert11; residue cases generated)
  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import lang.HeckePrime19

namespace Inert19

open FTAChain DetChain LibInt LibGcd YMChain FiniteRecChain Frobenius Euc19 Prim19 Uniq19 Prime19 HeckeMult19

variable (P : Nat)

theorem prodD (X Z K M c s D : Int) (hX : X = D * K + c) (hZ : Z = D * M + s) :
    X * Z = D * (D * K * M + K * s + c * M) + c * s := by
  rw [hX, hZ]; lib_int

theorem prod19 (X Z K M c s : Int) (hX : X = 19 * K + c) (hZ : Z = 19 * M + s) :
    X * Z = 19 * (19 * K * M + K * s + c * M) + c * s := prodD X Z K M c s 19 hX hZ

set_option maxHeartbeats 0 in
theorem nsq_0 (N k X : Int) (key : N = 0 + 19 * X) (h : N = 19 * k + 2 ∨ N = 19 * k + 3 ∨ N = 19 * k + 8 ∨ N = 19 * k + 10 ∨ N = 19 * k + 12 ∨ N = 19 * k + 13 ∨ N = 19 * k + 14 ∨ N = 19 * k + 15 ∨ N = 19 * k + 18) : False := by
  rcases h with h | h | h | h | h | h | h | h | h
  · exact Sq2Prim8.noM 18 (k + -X + -(-1)) 16 1 (by calc (19 : Int) * (k + -X + -(-1)) = (19 * k + 2) + -(0 + 19 * X) + 17 + -(-2) + (0 + -2) := by lib_int
        _ = N + -N + 17 := by rw [← h, ← key]; lib_int
        _ = 17 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (k + -X + -(-1)) 15 2 (by calc (19 : Int) * (k + -X + -(-1)) = (19 * k + 3) + -(0 + 19 * X) + 16 + -(-3) + (0 + -3) := by lib_int
        _ = N + -N + 16 := by rw [← h, ← key]; lib_int
        _ = 16 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (k + -X + -(-1)) 10 7 (by calc (19 : Int) * (k + -X + -(-1)) = (19 * k + 8) + -(0 + 19 * X) + 11 + -(-8) + (0 + -8) := by lib_int
        _ = N + -N + 11 := by rw [← h, ← key]; lib_int
        _ = 11 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (k + -X + -(-1)) 8 9 (by calc (19 : Int) * (k + -X + -(-1)) = (19 * k + 10) + -(0 + 19 * X) + 9 + -(-10) + (0 + -10) := by lib_int
        _ = N + -N + 9 := by rw [← h, ← key]; lib_int
        _ = 9 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (k + -X + -(-1)) 6 11 (by calc (19 : Int) * (k + -X + -(-1)) = (19 * k + 12) + -(0 + 19 * X) + 7 + -(-12) + (0 + -12) := by lib_int
        _ = N + -N + 7 := by rw [← h, ← key]; lib_int
        _ = 7 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (k + -X + -(-1)) 5 12 (by calc (19 : Int) * (k + -X + -(-1)) = (19 * k + 13) + -(0 + 19 * X) + 6 + -(-13) + (0 + -13) := by lib_int
        _ = N + -N + 6 := by rw [← h, ← key]; lib_int
        _ = 6 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (k + -X + -(-1)) 4 13 (by calc (19 : Int) * (k + -X + -(-1)) = (19 * k + 14) + -(0 + 19 * X) + 5 + -(-14) + (0 + -14) := by lib_int
        _ = N + -N + 5 := by rw [← h, ← key]; lib_int
        _ = 5 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (k + -X + -(-1)) 3 14 (by calc (19 : Int) * (k + -X + -(-1)) = (19 * k + 15) + -(0 + 19 * X) + 4 + -(-15) + (0 + -15) := by lib_int
        _ = N + -N + 4 := by rw [← h, ← key]; lib_int
        _ = 4 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (k + -X + -(-1)) 0 17 (by calc (19 : Int) * (k + -X + -(-1)) = (19 * k + 18) + -(0 + 19 * X) + 1 + -(-18) + (0 + -18) := by lib_int
        _ = N + -N + 1 := by rw [← h, ← key]; lib_int
        _ = 1 := by lib_int) rfl

set_option maxHeartbeats 0 in
theorem nsq_1 (N k X : Int) (key : N = 1 + 19 * X) (h : N = 19 * k + 2 ∨ N = 19 * k + 3 ∨ N = 19 * k + 8 ∨ N = 19 * k + 10 ∨ N = 19 * k + 12 ∨ N = 19 * k + 13 ∨ N = 19 * k + 14 ∨ N = 19 * k + 15 ∨ N = 19 * k + 18) : False := by
  rcases h with h | h | h | h | h | h | h | h | h
  · exact Sq2Prim8.noM 18 (k + -X + -(-1)) 17 0 (by calc (19 : Int) * (k + -X + -(-1)) = (19 * k + 2) + -(1 + 19 * X) + 18 + -(-1) + (1 + -2) := by lib_int
        _ = N + -N + 18 := by rw [← h, ← key]; lib_int
        _ = 18 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (k + -X + -(-1)) 16 1 (by calc (19 : Int) * (k + -X + -(-1)) = (19 * k + 3) + -(1 + 19 * X) + 17 + -(-2) + (1 + -3) := by lib_int
        _ = N + -N + 17 := by rw [← h, ← key]; lib_int
        _ = 17 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (k + -X + -(-1)) 11 6 (by calc (19 : Int) * (k + -X + -(-1)) = (19 * k + 8) + -(1 + 19 * X) + 12 + -(-7) + (1 + -8) := by lib_int
        _ = N + -N + 12 := by rw [← h, ← key]; lib_int
        _ = 12 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (k + -X + -(-1)) 9 8 (by calc (19 : Int) * (k + -X + -(-1)) = (19 * k + 10) + -(1 + 19 * X) + 10 + -(-9) + (1 + -10) := by lib_int
        _ = N + -N + 10 := by rw [← h, ← key]; lib_int
        _ = 10 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (k + -X + -(-1)) 7 10 (by calc (19 : Int) * (k + -X + -(-1)) = (19 * k + 12) + -(1 + 19 * X) + 8 + -(-11) + (1 + -12) := by lib_int
        _ = N + -N + 8 := by rw [← h, ← key]; lib_int
        _ = 8 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (k + -X + -(-1)) 6 11 (by calc (19 : Int) * (k + -X + -(-1)) = (19 * k + 13) + -(1 + 19 * X) + 7 + -(-12) + (1 + -13) := by lib_int
        _ = N + -N + 7 := by rw [← h, ← key]; lib_int
        _ = 7 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (k + -X + -(-1)) 5 12 (by calc (19 : Int) * (k + -X + -(-1)) = (19 * k + 14) + -(1 + 19 * X) + 6 + -(-13) + (1 + -14) := by lib_int
        _ = N + -N + 6 := by rw [← h, ← key]; lib_int
        _ = 6 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (k + -X + -(-1)) 4 13 (by calc (19 : Int) * (k + -X + -(-1)) = (19 * k + 15) + -(1 + 19 * X) + 5 + -(-14) + (1 + -15) := by lib_int
        _ = N + -N + 5 := by rw [← h, ← key]; lib_int
        _ = 5 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (k + -X + -(-1)) 1 16 (by calc (19 : Int) * (k + -X + -(-1)) = (19 * k + 18) + -(1 + 19 * X) + 2 + -(-17) + (1 + -18) := by lib_int
        _ = N + -N + 2 := by rw [← h, ← key]; lib_int
        _ = 2 := by lib_int) rfl

set_option maxHeartbeats 0 in
theorem nsq_2 (N k X : Int) (key : N = 4 + 19 * X) (h : N = 19 * k + 2 ∨ N = 19 * k + 3 ∨ N = 19 * k + 8 ∨ N = 19 * k + 10 ∨ N = 19 * k + 12 ∨ N = 19 * k + 13 ∨ N = 19 * k + 14 ∨ N = 19 * k + 15 ∨ N = 19 * k + 18) : False := by
  rcases h with h | h | h | h | h | h | h | h | h
  · exact Sq2Prim8.noM 18 (k + -X + -(0)) 1 16 (by calc (19 : Int) * (k + -X + -(0)) = (19 * k + 2) + -(4 + 19 * X) + 2 + -(2) + (4 + -2) := by lib_int
        _ = N + -N + 2 := by rw [← h, ← key]; lib_int
        _ = 2 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (k + -X + -(0)) 0 17 (by calc (19 : Int) * (k + -X + -(0)) = (19 * k + 3) + -(4 + 19 * X) + 1 + -(1) + (4 + -3) := by lib_int
        _ = N + -N + 1 := by rw [← h, ← key]; lib_int
        _ = 1 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (k + -X + -(-1)) 14 3 (by calc (19 : Int) * (k + -X + -(-1)) = (19 * k + 8) + -(4 + 19 * X) + 15 + -(-4) + (4 + -8) := by lib_int
        _ = N + -N + 15 := by rw [← h, ← key]; lib_int
        _ = 15 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (k + -X + -(-1)) 12 5 (by calc (19 : Int) * (k + -X + -(-1)) = (19 * k + 10) + -(4 + 19 * X) + 13 + -(-6) + (4 + -10) := by lib_int
        _ = N + -N + 13 := by rw [← h, ← key]; lib_int
        _ = 13 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (k + -X + -(-1)) 10 7 (by calc (19 : Int) * (k + -X + -(-1)) = (19 * k + 12) + -(4 + 19 * X) + 11 + -(-8) + (4 + -12) := by lib_int
        _ = N + -N + 11 := by rw [← h, ← key]; lib_int
        _ = 11 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (k + -X + -(-1)) 9 8 (by calc (19 : Int) * (k + -X + -(-1)) = (19 * k + 13) + -(4 + 19 * X) + 10 + -(-9) + (4 + -13) := by lib_int
        _ = N + -N + 10 := by rw [← h, ← key]; lib_int
        _ = 10 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (k + -X + -(-1)) 8 9 (by calc (19 : Int) * (k + -X + -(-1)) = (19 * k + 14) + -(4 + 19 * X) + 9 + -(-10) + (4 + -14) := by lib_int
        _ = N + -N + 9 := by rw [← h, ← key]; lib_int
        _ = 9 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (k + -X + -(-1)) 7 10 (by calc (19 : Int) * (k + -X + -(-1)) = (19 * k + 15) + -(4 + 19 * X) + 8 + -(-11) + (4 + -15) := by lib_int
        _ = N + -N + 8 := by rw [← h, ← key]; lib_int
        _ = 8 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (k + -X + -(-1)) 4 13 (by calc (19 : Int) * (k + -X + -(-1)) = (19 * k + 18) + -(4 + 19 * X) + 5 + -(-14) + (4 + -18) := by lib_int
        _ = N + -N + 5 := by rw [← h, ← key]; lib_int
        _ = 5 := by lib_int) rfl

set_option maxHeartbeats 0 in
theorem nsq_3 (N k X : Int) (key : N = 9 + 19 * X) (h : N = 19 * k + 2 ∨ N = 19 * k + 3 ∨ N = 19 * k + 8 ∨ N = 19 * k + 10 ∨ N = 19 * k + 12 ∨ N = 19 * k + 13 ∨ N = 19 * k + 14 ∨ N = 19 * k + 15 ∨ N = 19 * k + 18) : False := by
  rcases h with h | h | h | h | h | h | h | h | h
  · exact Sq2Prim8.noM 18 (k + -X + -(0)) 6 11 (by calc (19 : Int) * (k + -X + -(0)) = (19 * k + 2) + -(9 + 19 * X) + 7 + -(7) + (9 + -2) := by lib_int
        _ = N + -N + 7 := by rw [← h, ← key]; lib_int
        _ = 7 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (k + -X + -(0)) 5 12 (by calc (19 : Int) * (k + -X + -(0)) = (19 * k + 3) + -(9 + 19 * X) + 6 + -(6) + (9 + -3) := by lib_int
        _ = N + -N + 6 := by rw [← h, ← key]; lib_int
        _ = 6 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (k + -X + -(0)) 0 17 (by calc (19 : Int) * (k + -X + -(0)) = (19 * k + 8) + -(9 + 19 * X) + 1 + -(1) + (9 + -8) := by lib_int
        _ = N + -N + 1 := by rw [← h, ← key]; lib_int
        _ = 1 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (k + -X + -(-1)) 17 0 (by calc (19 : Int) * (k + -X + -(-1)) = (19 * k + 10) + -(9 + 19 * X) + 18 + -(-1) + (9 + -10) := by lib_int
        _ = N + -N + 18 := by rw [← h, ← key]; lib_int
        _ = 18 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (k + -X + -(-1)) 15 2 (by calc (19 : Int) * (k + -X + -(-1)) = (19 * k + 12) + -(9 + 19 * X) + 16 + -(-3) + (9 + -12) := by lib_int
        _ = N + -N + 16 := by rw [← h, ← key]; lib_int
        _ = 16 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (k + -X + -(-1)) 14 3 (by calc (19 : Int) * (k + -X + -(-1)) = (19 * k + 13) + -(9 + 19 * X) + 15 + -(-4) + (9 + -13) := by lib_int
        _ = N + -N + 15 := by rw [← h, ← key]; lib_int
        _ = 15 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (k + -X + -(-1)) 13 4 (by calc (19 : Int) * (k + -X + -(-1)) = (19 * k + 14) + -(9 + 19 * X) + 14 + -(-5) + (9 + -14) := by lib_int
        _ = N + -N + 14 := by rw [← h, ← key]; lib_int
        _ = 14 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (k + -X + -(-1)) 12 5 (by calc (19 : Int) * (k + -X + -(-1)) = (19 * k + 15) + -(9 + 19 * X) + 13 + -(-6) + (9 + -15) := by lib_int
        _ = N + -N + 13 := by rw [← h, ← key]; lib_int
        _ = 13 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (k + -X + -(-1)) 9 8 (by calc (19 : Int) * (k + -X + -(-1)) = (19 * k + 18) + -(9 + 19 * X) + 10 + -(-9) + (9 + -18) := by lib_int
        _ = N + -N + 10 := by rw [← h, ← key]; lib_int
        _ = 10 := by lib_int) rfl

set_option maxHeartbeats 0 in
theorem nsq_4 (N k X : Int) (key : N = 16 + 19 * X) (h : N = 19 * k + 2 ∨ N = 19 * k + 3 ∨ N = 19 * k + 8 ∨ N = 19 * k + 10 ∨ N = 19 * k + 12 ∨ N = 19 * k + 13 ∨ N = 19 * k + 14 ∨ N = 19 * k + 15 ∨ N = 19 * k + 18) : False := by
  rcases h with h | h | h | h | h | h | h | h | h
  · exact Sq2Prim8.noM 18 (k + -X + -(0)) 13 4 (by calc (19 : Int) * (k + -X + -(0)) = (19 * k + 2) + -(16 + 19 * X) + 14 + -(14) + (16 + -2) := by lib_int
        _ = N + -N + 14 := by rw [← h, ← key]; lib_int
        _ = 14 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (k + -X + -(0)) 12 5 (by calc (19 : Int) * (k + -X + -(0)) = (19 * k + 3) + -(16 + 19 * X) + 13 + -(13) + (16 + -3) := by lib_int
        _ = N + -N + 13 := by rw [← h, ← key]; lib_int
        _ = 13 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (k + -X + -(0)) 7 10 (by calc (19 : Int) * (k + -X + -(0)) = (19 * k + 8) + -(16 + 19 * X) + 8 + -(8) + (16 + -8) := by lib_int
        _ = N + -N + 8 := by rw [← h, ← key]; lib_int
        _ = 8 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (k + -X + -(0)) 5 12 (by calc (19 : Int) * (k + -X + -(0)) = (19 * k + 10) + -(16 + 19 * X) + 6 + -(6) + (16 + -10) := by lib_int
        _ = N + -N + 6 := by rw [← h, ← key]; lib_int
        _ = 6 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (k + -X + -(0)) 3 14 (by calc (19 : Int) * (k + -X + -(0)) = (19 * k + 12) + -(16 + 19 * X) + 4 + -(4) + (16 + -12) := by lib_int
        _ = N + -N + 4 := by rw [← h, ← key]; lib_int
        _ = 4 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (k + -X + -(0)) 2 15 (by calc (19 : Int) * (k + -X + -(0)) = (19 * k + 13) + -(16 + 19 * X) + 3 + -(3) + (16 + -13) := by lib_int
        _ = N + -N + 3 := by rw [← h, ← key]; lib_int
        _ = 3 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (k + -X + -(0)) 1 16 (by calc (19 : Int) * (k + -X + -(0)) = (19 * k + 14) + -(16 + 19 * X) + 2 + -(2) + (16 + -14) := by lib_int
        _ = N + -N + 2 := by rw [← h, ← key]; lib_int
        _ = 2 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (k + -X + -(0)) 0 17 (by calc (19 : Int) * (k + -X + -(0)) = (19 * k + 15) + -(16 + 19 * X) + 1 + -(1) + (16 + -15) := by lib_int
        _ = N + -N + 1 := by rw [← h, ← key]; lib_int
        _ = 1 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (k + -X + -(-1)) 16 1 (by calc (19 : Int) * (k + -X + -(-1)) = (19 * k + 18) + -(16 + 19 * X) + 17 + -(-2) + (16 + -18) := by lib_int
        _ = N + -N + 17 := by rw [← h, ← key]; lib_int
        _ = 17 := by lib_int) rfl

set_option maxHeartbeats 0 in
theorem nsq_5 (N k X : Int) (key : N = 25 + 19 * X) (h : N = 19 * k + 2 ∨ N = 19 * k + 3 ∨ N = 19 * k + 8 ∨ N = 19 * k + 10 ∨ N = 19 * k + 12 ∨ N = 19 * k + 13 ∨ N = 19 * k + 14 ∨ N = 19 * k + 15 ∨ N = 19 * k + 18) : False := by
  rcases h with h | h | h | h | h | h | h | h | h
  · exact Sq2Prim8.noM 18 (k + -X + -(1)) 3 14 (by calc (19 : Int) * (k + -X + -(1)) = (19 * k + 2) + -(25 + 19 * X) + 4 + -(23) + (25 + -2) := by lib_int
        _ = N + -N + 4 := by rw [← h, ← key]; lib_int
        _ = 4 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (k + -X + -(1)) 2 15 (by calc (19 : Int) * (k + -X + -(1)) = (19 * k + 3) + -(25 + 19 * X) + 3 + -(22) + (25 + -3) := by lib_int
        _ = N + -N + 3 := by rw [← h, ← key]; lib_int
        _ = 3 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (k + -X + -(0)) 16 1 (by calc (19 : Int) * (k + -X + -(0)) = (19 * k + 8) + -(25 + 19 * X) + 17 + -(17) + (25 + -8) := by lib_int
        _ = N + -N + 17 := by rw [← h, ← key]; lib_int
        _ = 17 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (k + -X + -(0)) 14 3 (by calc (19 : Int) * (k + -X + -(0)) = (19 * k + 10) + -(25 + 19 * X) + 15 + -(15) + (25 + -10) := by lib_int
        _ = N + -N + 15 := by rw [← h, ← key]; lib_int
        _ = 15 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (k + -X + -(0)) 12 5 (by calc (19 : Int) * (k + -X + -(0)) = (19 * k + 12) + -(25 + 19 * X) + 13 + -(13) + (25 + -12) := by lib_int
        _ = N + -N + 13 := by rw [← h, ← key]; lib_int
        _ = 13 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (k + -X + -(0)) 11 6 (by calc (19 : Int) * (k + -X + -(0)) = (19 * k + 13) + -(25 + 19 * X) + 12 + -(12) + (25 + -13) := by lib_int
        _ = N + -N + 12 := by rw [← h, ← key]; lib_int
        _ = 12 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (k + -X + -(0)) 10 7 (by calc (19 : Int) * (k + -X + -(0)) = (19 * k + 14) + -(25 + 19 * X) + 11 + -(11) + (25 + -14) := by lib_int
        _ = N + -N + 11 := by rw [← h, ← key]; lib_int
        _ = 11 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (k + -X + -(0)) 9 8 (by calc (19 : Int) * (k + -X + -(0)) = (19 * k + 15) + -(25 + 19 * X) + 10 + -(10) + (25 + -15) := by lib_int
        _ = N + -N + 10 := by rw [← h, ← key]; lib_int
        _ = 10 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (k + -X + -(0)) 6 11 (by calc (19 : Int) * (k + -X + -(0)) = (19 * k + 18) + -(25 + 19 * X) + 7 + -(7) + (25 + -18) := by lib_int
        _ = N + -N + 7 := by rw [← h, ← key]; lib_int
        _ = 7 := by lib_int) rfl

set_option maxHeartbeats 0 in
theorem nsq_6 (N k X : Int) (key : N = 36 + 19 * X) (h : N = 19 * k + 2 ∨ N = 19 * k + 3 ∨ N = 19 * k + 8 ∨ N = 19 * k + 10 ∨ N = 19 * k + 12 ∨ N = 19 * k + 13 ∨ N = 19 * k + 14 ∨ N = 19 * k + 15 ∨ N = 19 * k + 18) : False := by
  rcases h with h | h | h | h | h | h | h | h | h
  · exact Sq2Prim8.noM 18 (k + -X + -(1)) 14 3 (by calc (19 : Int) * (k + -X + -(1)) = (19 * k + 2) + -(36 + 19 * X) + 15 + -(34) + (36 + -2) := by lib_int
        _ = N + -N + 15 := by rw [← h, ← key]; lib_int
        _ = 15 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (k + -X + -(1)) 13 4 (by calc (19 : Int) * (k + -X + -(1)) = (19 * k + 3) + -(36 + 19 * X) + 14 + -(33) + (36 + -3) := by lib_int
        _ = N + -N + 14 := by rw [← h, ← key]; lib_int
        _ = 14 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (k + -X + -(1)) 8 9 (by calc (19 : Int) * (k + -X + -(1)) = (19 * k + 8) + -(36 + 19 * X) + 9 + -(28) + (36 + -8) := by lib_int
        _ = N + -N + 9 := by rw [← h, ← key]; lib_int
        _ = 9 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (k + -X + -(1)) 6 11 (by calc (19 : Int) * (k + -X + -(1)) = (19 * k + 10) + -(36 + 19 * X) + 7 + -(26) + (36 + -10) := by lib_int
        _ = N + -N + 7 := by rw [← h, ← key]; lib_int
        _ = 7 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (k + -X + -(1)) 4 13 (by calc (19 : Int) * (k + -X + -(1)) = (19 * k + 12) + -(36 + 19 * X) + 5 + -(24) + (36 + -12) := by lib_int
        _ = N + -N + 5 := by rw [← h, ← key]; lib_int
        _ = 5 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (k + -X + -(1)) 3 14 (by calc (19 : Int) * (k + -X + -(1)) = (19 * k + 13) + -(36 + 19 * X) + 4 + -(23) + (36 + -13) := by lib_int
        _ = N + -N + 4 := by rw [← h, ← key]; lib_int
        _ = 4 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (k + -X + -(1)) 2 15 (by calc (19 : Int) * (k + -X + -(1)) = (19 * k + 14) + -(36 + 19 * X) + 3 + -(22) + (36 + -14) := by lib_int
        _ = N + -N + 3 := by rw [← h, ← key]; lib_int
        _ = 3 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (k + -X + -(1)) 1 16 (by calc (19 : Int) * (k + -X + -(1)) = (19 * k + 15) + -(36 + 19 * X) + 2 + -(21) + (36 + -15) := by lib_int
        _ = N + -N + 2 := by rw [← h, ← key]; lib_int
        _ = 2 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (k + -X + -(0)) 17 0 (by calc (19 : Int) * (k + -X + -(0)) = (19 * k + 18) + -(36 + 19 * X) + 18 + -(18) + (36 + -18) := by lib_int
        _ = N + -N + 18 := by rw [← h, ← key]; lib_int
        _ = 18 := by lib_int) rfl

set_option maxHeartbeats 0 in
theorem nsq_7 (N k X : Int) (key : N = 49 + 19 * X) (h : N = 19 * k + 2 ∨ N = 19 * k + 3 ∨ N = 19 * k + 8 ∨ N = 19 * k + 10 ∨ N = 19 * k + 12 ∨ N = 19 * k + 13 ∨ N = 19 * k + 14 ∨ N = 19 * k + 15 ∨ N = 19 * k + 18) : False := by
  rcases h with h | h | h | h | h | h | h | h | h
  · exact Sq2Prim8.noM 18 (k + -X + -(2)) 8 9 (by calc (19 : Int) * (k + -X + -(2)) = (19 * k + 2) + -(49 + 19 * X) + 9 + -(47) + (49 + -2) := by lib_int
        _ = N + -N + 9 := by rw [← h, ← key]; lib_int
        _ = 9 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (k + -X + -(2)) 7 10 (by calc (19 : Int) * (k + -X + -(2)) = (19 * k + 3) + -(49 + 19 * X) + 8 + -(46) + (49 + -3) := by lib_int
        _ = N + -N + 8 := by rw [← h, ← key]; lib_int
        _ = 8 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (k + -X + -(2)) 2 15 (by calc (19 : Int) * (k + -X + -(2)) = (19 * k + 8) + -(49 + 19 * X) + 3 + -(41) + (49 + -8) := by lib_int
        _ = N + -N + 3 := by rw [← h, ← key]; lib_int
        _ = 3 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (k + -X + -(2)) 0 17 (by calc (19 : Int) * (k + -X + -(2)) = (19 * k + 10) + -(49 + 19 * X) + 1 + -(39) + (49 + -10) := by lib_int
        _ = N + -N + 1 := by rw [← h, ← key]; lib_int
        _ = 1 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (k + -X + -(1)) 17 0 (by calc (19 : Int) * (k + -X + -(1)) = (19 * k + 12) + -(49 + 19 * X) + 18 + -(37) + (49 + -12) := by lib_int
        _ = N + -N + 18 := by rw [← h, ← key]; lib_int
        _ = 18 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (k + -X + -(1)) 16 1 (by calc (19 : Int) * (k + -X + -(1)) = (19 * k + 13) + -(49 + 19 * X) + 17 + -(36) + (49 + -13) := by lib_int
        _ = N + -N + 17 := by rw [← h, ← key]; lib_int
        _ = 17 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (k + -X + -(1)) 15 2 (by calc (19 : Int) * (k + -X + -(1)) = (19 * k + 14) + -(49 + 19 * X) + 16 + -(35) + (49 + -14) := by lib_int
        _ = N + -N + 16 := by rw [← h, ← key]; lib_int
        _ = 16 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (k + -X + -(1)) 14 3 (by calc (19 : Int) * (k + -X + -(1)) = (19 * k + 15) + -(49 + 19 * X) + 15 + -(34) + (49 + -15) := by lib_int
        _ = N + -N + 15 := by rw [← h, ← key]; lib_int
        _ = 15 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (k + -X + -(1)) 11 6 (by calc (19 : Int) * (k + -X + -(1)) = (19 * k + 18) + -(49 + 19 * X) + 12 + -(31) + (49 + -18) := by lib_int
        _ = N + -N + 12 := by rw [← h, ← key]; lib_int
        _ = 12 := by lib_int) rfl

set_option maxHeartbeats 0 in
theorem nsq_8 (N k X : Int) (key : N = 64 + 19 * X) (h : N = 19 * k + 2 ∨ N = 19 * k + 3 ∨ N = 19 * k + 8 ∨ N = 19 * k + 10 ∨ N = 19 * k + 12 ∨ N = 19 * k + 13 ∨ N = 19 * k + 14 ∨ N = 19 * k + 15 ∨ N = 19 * k + 18) : False := by
  rcases h with h | h | h | h | h | h | h | h | h
  · exact Sq2Prim8.noM 18 (k + -X + -(3)) 4 13 (by calc (19 : Int) * (k + -X + -(3)) = (19 * k + 2) + -(64 + 19 * X) + 5 + -(62) + (64 + -2) := by lib_int
        _ = N + -N + 5 := by rw [← h, ← key]; lib_int
        _ = 5 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (k + -X + -(3)) 3 14 (by calc (19 : Int) * (k + -X + -(3)) = (19 * k + 3) + -(64 + 19 * X) + 4 + -(61) + (64 + -3) := by lib_int
        _ = N + -N + 4 := by rw [← h, ← key]; lib_int
        _ = 4 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (k + -X + -(2)) 17 0 (by calc (19 : Int) * (k + -X + -(2)) = (19 * k + 8) + -(64 + 19 * X) + 18 + -(56) + (64 + -8) := by lib_int
        _ = N + -N + 18 := by rw [← h, ← key]; lib_int
        _ = 18 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (k + -X + -(2)) 15 2 (by calc (19 : Int) * (k + -X + -(2)) = (19 * k + 10) + -(64 + 19 * X) + 16 + -(54) + (64 + -10) := by lib_int
        _ = N + -N + 16 := by rw [← h, ← key]; lib_int
        _ = 16 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (k + -X + -(2)) 13 4 (by calc (19 : Int) * (k + -X + -(2)) = (19 * k + 12) + -(64 + 19 * X) + 14 + -(52) + (64 + -12) := by lib_int
        _ = N + -N + 14 := by rw [← h, ← key]; lib_int
        _ = 14 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (k + -X + -(2)) 12 5 (by calc (19 : Int) * (k + -X + -(2)) = (19 * k + 13) + -(64 + 19 * X) + 13 + -(51) + (64 + -13) := by lib_int
        _ = N + -N + 13 := by rw [← h, ← key]; lib_int
        _ = 13 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (k + -X + -(2)) 11 6 (by calc (19 : Int) * (k + -X + -(2)) = (19 * k + 14) + -(64 + 19 * X) + 12 + -(50) + (64 + -14) := by lib_int
        _ = N + -N + 12 := by rw [← h, ← key]; lib_int
        _ = 12 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (k + -X + -(2)) 10 7 (by calc (19 : Int) * (k + -X + -(2)) = (19 * k + 15) + -(64 + 19 * X) + 11 + -(49) + (64 + -15) := by lib_int
        _ = N + -N + 11 := by rw [← h, ← key]; lib_int
        _ = 11 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (k + -X + -(2)) 7 10 (by calc (19 : Int) * (k + -X + -(2)) = (19 * k + 18) + -(64 + 19 * X) + 8 + -(46) + (64 + -18) := by lib_int
        _ = N + -N + 8 := by rw [← h, ← key]; lib_int
        _ = 8 := by lib_int) rfl

set_option maxHeartbeats 0 in
theorem nsq_9 (N k X : Int) (key : N = 81 + 19 * X) (h : N = 19 * k + 2 ∨ N = 19 * k + 3 ∨ N = 19 * k + 8 ∨ N = 19 * k + 10 ∨ N = 19 * k + 12 ∨ N = 19 * k + 13 ∨ N = 19 * k + 14 ∨ N = 19 * k + 15 ∨ N = 19 * k + 18) : False := by
  rcases h with h | h | h | h | h | h | h | h | h
  · exact Sq2Prim8.noM 18 (k + -X + -(4)) 2 15 (by calc (19 : Int) * (k + -X + -(4)) = (19 * k + 2) + -(81 + 19 * X) + 3 + -(79) + (81 + -2) := by lib_int
        _ = N + -N + 3 := by rw [← h, ← key]; lib_int
        _ = 3 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (k + -X + -(4)) 1 16 (by calc (19 : Int) * (k + -X + -(4)) = (19 * k + 3) + -(81 + 19 * X) + 2 + -(78) + (81 + -3) := by lib_int
        _ = N + -N + 2 := by rw [← h, ← key]; lib_int
        _ = 2 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (k + -X + -(3)) 15 2 (by calc (19 : Int) * (k + -X + -(3)) = (19 * k + 8) + -(81 + 19 * X) + 16 + -(73) + (81 + -8) := by lib_int
        _ = N + -N + 16 := by rw [← h, ← key]; lib_int
        _ = 16 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (k + -X + -(3)) 13 4 (by calc (19 : Int) * (k + -X + -(3)) = (19 * k + 10) + -(81 + 19 * X) + 14 + -(71) + (81 + -10) := by lib_int
        _ = N + -N + 14 := by rw [← h, ← key]; lib_int
        _ = 14 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (k + -X + -(3)) 11 6 (by calc (19 : Int) * (k + -X + -(3)) = (19 * k + 12) + -(81 + 19 * X) + 12 + -(69) + (81 + -12) := by lib_int
        _ = N + -N + 12 := by rw [← h, ← key]; lib_int
        _ = 12 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (k + -X + -(3)) 10 7 (by calc (19 : Int) * (k + -X + -(3)) = (19 * k + 13) + -(81 + 19 * X) + 11 + -(68) + (81 + -13) := by lib_int
        _ = N + -N + 11 := by rw [← h, ← key]; lib_int
        _ = 11 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (k + -X + -(3)) 9 8 (by calc (19 : Int) * (k + -X + -(3)) = (19 * k + 14) + -(81 + 19 * X) + 10 + -(67) + (81 + -14) := by lib_int
        _ = N + -N + 10 := by rw [← h, ← key]; lib_int
        _ = 10 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (k + -X + -(3)) 8 9 (by calc (19 : Int) * (k + -X + -(3)) = (19 * k + 15) + -(81 + 19 * X) + 9 + -(66) + (81 + -15) := by lib_int
        _ = N + -N + 9 := by rw [← h, ← key]; lib_int
        _ = 9 := by lib_int) rfl
  · exact Sq2Prim8.noM 18 (k + -X + -(3)) 5 12 (by calc (19 : Int) * (k + -X + -(3)) = (19 * k + 18) + -(81 + 19 * X) + 6 + -(63) + (81 + -18) := by lib_int
        _ = N + -N + 6 := by rw [← h, ← key]; lib_int
        _ = 6 := by lib_int) rfl

set_option maxHeartbeats 0 in
theorem en_mod19 (z : Int × Int) (k : Int) (h : en z = 19 * k + 2 ∨ en z = 19 * k + 3 ∨ en z = 19 * k + 8 ∨ en z = 19 * k + 10 ∨ en z = 19 * k + 12 ∨ en z = 19 * k + 13 ∨ en z = 19 * k + 14 ∨ en z = 19 * k + 15 ∨ en z = 19 * k + 18) : False := by
  obtain ⟨a, b⟩ := z
  have hn : en (a, b) = a * a + a * b + 5 * (b * b) := rfl
  obtain ⟨q, r, hq, hr⟩ := GaussEuclid.rnd (a + 10 * b) 18
  have hq' : a + 10 * b = 19 * q + r := by rw [hq]; show q * 19 + r = 19 * q + r; lib_int
  have key : en (a, b) = r * r + 19 * (19 * q * q + 2 * q * r + a * a + -en (a, b)) := by
    have e20 : 20 * en (a, b) = (a + 10 * b) * (a + 10 * b) + 19 * (a * a) := by rw [hn]; lib_int
    rw [hq'] at e20
    calc en (a, b) = 20 * en (a, b) + -(19 * en (a, b)) := by lib_int
      _ = (19 * q + r) * (19 * q + r) + 19 * (a * a) + -(19 * en (a, b)) := by rw [e20]
      _ = _ := by rw [prod19 (19 * q + r) (19 * q + r) q q r r rfl rfl]; generalize 19 * q * q = Q; lib_int
  generalize en (a, b) = N at key h
  generalize 19 * q * q + 2 * q * r + a * a + -N = X at key
  have cases_r : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = -1 ∨ r = -2 ∨ r = -3 ∨ r = -4 ∨ r = -5 ∨ r = -6 ∨ r = -7 ∨ r = -8 ∨ r = -9 := by
    cases r with
    | ofNat t =>
      match t, hr with
      | 0, _ => exact (Or.inl (rfl))
      | 1, _ => exact (Or.inr (Or.inl (rfl)))
      | 2, _ => exact (Or.inr (Or.inr (Or.inl (rfl))))
      | 3, _ => exact (Or.inr (Or.inr (Or.inr (Or.inl (rfl)))))
      | 4, _ => exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (rfl))))))
      | 5, _ => exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (rfl)))))))
      | 6, _ => exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (rfl))))))))
      | 7, _ => exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (rfl)))))))))
      | 8, _ => exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (rfl))))))))))
      | 9, _ => exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (rfl)))))))))))
      | t + 10, hr' =>
        exfalso
        have : 2 * (t + 10) ≤ 19 := hr'
        rw [show 2 * (t + 10) = 2 * t + 1 + 19 by lib_nat] at this
        exact Nat.not_succ_le_self 19 (Nat.le_trans (Nat.add_le_add_right (Nat.zero_le (2 * t)) 20) (Nat.le_trans (Nat.le_of_eq (by lib_nat)) this))
    | negSucc t =>
      match t, hr with
      | 0, _ => exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (rfl))))))))))))
      | 1, _ => exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (rfl)))))))))))))
      | 2, _ => exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (rfl))))))))))))))
      | 3, _ => exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (rfl)))))))))))))))
      | 4, _ => exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (rfl))))))))))))))))
      | 5, _ => exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (rfl)))))))))))))))))
      | 6, _ => exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (rfl))))))))))))))))))
      | 7, _ => exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (rfl)))))))))))))))))))
      | 8, _ => exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))))))))
      | t + 9, hr' =>
        exfalso
        have : 2 * (t + 10) ≤ 19 := hr'
        rw [show 2 * (t + 10) = 2 * t + 1 + 19 by lib_nat] at this
        exact Nat.not_succ_le_self 19 (Nat.le_trans (Nat.add_le_add_right (Nat.zero_le (2 * t)) 20) (Nat.le_trans (Nat.le_of_eq (by lib_nat)) this))
  rcases cases_r with e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e <;> rw [e] at key
  · exact nsq_0 N k X (by rw [key]; lib_int) h
  · exact nsq_1 N k X (by rw [key]; lib_int) h
  · exact nsq_2 N k X (by rw [key]; lib_int) h
  · exact nsq_3 N k X (by rw [key]; lib_int) h
  · exact nsq_4 N k X (by rw [key]; lib_int) h
  · exact nsq_5 N k X (by rw [key]; lib_int) h
  · exact nsq_6 N k X (by rw [key]; lib_int) h
  · exact nsq_7 N k X (by rw [key]; lib_int) h
  · exact nsq_8 N k X (by rw [key]; lib_int) h
  · exact nsq_9 N k X (by rw [key]; lib_int) h
  · exact nsq_1 N k X (by rw [key]; lib_int) h
  · exact nsq_2 N k X (by rw [key]; lib_int) h
  · exact nsq_3 N k X (by rw [key]; lib_int) h
  · exact nsq_4 N k X (by rw [key]; lib_int) h
  · exact nsq_5 N k X (by rw [key]; lib_int) h
  · exact nsq_6 N k X (by rw [key]; lib_int) h
  · exact nsq_7 N k X (by rw [key]; lib_int) h
  · exact nsq_8 N k X (by rw [key]; lib_int) h
  · exact nsq_9 N k X (by rw [key]; lib_int) h

/-- **c_W(n) = 0 for n a non-square mod 19.** -/
theorem cw19_zero (W : Int × Int → Int × Int) (n : Nat) (k : Int) (hn : Int.ofNat n = 19 * k + 2 ∨ Int.ofNat n = 19 * k + 3 ∨ Int.ofNat n = 19 * k + 8 ∨ Int.ofNat n = 19 * k + 10 ∨ Int.ofNat n = 19 * k + 12 ∨ Int.ofNat n = 19 * k + 13 ∨ Int.ofNat n = 19 * k + 14 ∨ Int.ofNat n = 19 * k + 15 ∨ Int.ofNat n = 19 * k + 18) : cw19 W n = (Ring19.ring19 LibInt.intR).zero := by
  unfold cw19
  rw [sumK_ext (Ring19.ring19 LibInt.intR) _ (fun _ => (Ring19.ring19 LibInt.intR).zero) (fun z => by
    rw [I19_neg _ _ (fun h => en_mod19 z k (by rw [h.1]; exact hn))]; lib_ring)]
  exact zsum19 _

def Pi : Int × Int := (Int.ofNat (P + 1 + 1), 0)

theorem en_Pi : en (Pi P) = Int.ofNat ((P + 1 + 1) * (P + 1 + 1)) := by
  show Int.ofNat (P + 1 + 1) * Int.ofNat (P + 1 + 1) + Int.ofNat (P + 1 + 1) * 0 + 5 * (0 * 0) = Int.ofNat (P + 1 + 1) * Int.ofNat (P + 1 + 1)
  lib_int

theorem nrm_Pi : nrm (Pi P) = (P + 1 + 1) * (P + 1 + 1) := Int.ofNat.inj (by rw [nrm_cast, en_Pi])

theorem cj_Pi : cj (Pi P) = Pi P := Prod.ext (by show Int.ofNat (P + 1 + 1) + 0 = Int.ofNat (P + 1 + 1); lib_int) (by show -(0 : Int) = 0; rfl)

theorem not_p (hc : ∃ K, Int.ofNat (P + 1 + 1) = 19 * K + 2 ∨ Int.ofNat (P + 1 + 1) = 19 * K + 3 ∨ Int.ofNat (P + 1 + 1) = 19 * K + 8 ∨ Int.ofNat (P + 1 + 1) = 19 * K + 10 ∨ Int.ofNat (P + 1 + 1) = 19 * K + 12 ∨ Int.ofNat (P + 1 + 1) = 19 * K + 13 ∨ Int.ofNat (P + 1 + 1) = 19 * K + 14 ∨ Int.ofNat (P + 1 + 1) = 19 * K + 15 ∨ Int.ofNat (P + 1 + 1) = 19 * K + 18) (z : Int × Int) (h : nrm z = P + 1 + 1) : False := by
  obtain ⟨K, hK⟩ := hc
  exact en_mod19 z K (by rw [← nrm_cast, h]; exact hK)

theorem dvd_conv (hpr : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1) : ∀ d, d ∣ (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1 :=
  fun d ⟨c, hc⟩ => hpr d ⟨c, by rw [hc]; lib_nat⟩

/-- the two factor case: a b = p², p ∤ … ⇒ a = 1 or b = 1 (a = p is excluded separately). -/
theorem split_sq (hpr : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1) (a b : Nat) (h : a * b = (P + 1 + 1) * (P + 1 + 1)) :
    a = 1 ∨ b = 1 ∨ a = P + 1 + 1 := by
  cases euclid_prime (dvd_conv P hpr) (show (P + 1 + 1) ∣ a * b from ⟨P + 1 + 1, h⟩) with
  | inl ha =>
    obtain ⟨s, hs⟩ := ha
    have e : s * b = P + 1 + 1 := Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ (P + 1)) (by rw [show (P + 1 + 1) * (s * b) = (P + 1 + 1) * s * b by lib_nat, ← hs, h])
    cases hpr s ⟨b, by rw [← e]; lib_nat⟩ with
    | inl s1 => exact Or.inr (Or.inr (by rw [hs, s1]; lib_nat))
    | inr sp =>
      refine Or.inr (Or.inl ?_)
      rw [sp] at e
      exact Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ (P + 1)) (e.trans (Nat.mul_one _).symm)
  | inr hb =>
    obtain ⟨s, hs⟩ := hb
    have e : a * s = P + 1 + 1 := Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ (P + 1)) (by
      rw [show (P + 1 + 1) * (a * s) = a * ((P + 1 + 1) * s) by lib_nat, ← hs, h])
    cases hpr a ⟨s, by rw [← e]; lib_nat⟩ with
    | inl a1 => exact Or.inl a1
    | inr ap => exact Or.inr (Or.inr ap)

/-- **p ≡ 2 (mod 3) stays prime in ℤ[ω].** -/
theorem inert_div (hpr : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1) (hc : ∃ K, Int.ofNat (P + 1 + 1) = 19 * K + 2 ∨ Int.ofNat (P + 1 + 1) = 19 * K + 3 ∨ Int.ofNat (P + 1 + 1) = 19 * K + 8 ∨ Int.ofNat (P + 1 + 1) = 19 * K + 10 ∨ Int.ofNat (P + 1 + 1) = 19 * K + 12 ∨ Int.ofNat (P + 1 + 1) = 19 * K + 13 ∨ Int.ofNat (P + 1 + 1) = 19 * K + 14 ∨ Int.ofNat (P + 1 + 1) = 19 * K + 15 ∨ Int.ofNat (P + 1 + 1) = 19 * K + 18) (x y : Int × Int)
    (h : Dvd' (Pi P) ((Ring19.ring19 LibInt.intR).mul x y)) : Dvd' (Pi P) x ∨ Dvd' (Pi P) y := by
  match egcd_exists (Pi P) x with
  | ⟨d, X, Y, hd, ⟨c1, hc1⟩, ⟨c2, hc2⟩⟩ =>
    have hdc : nrm d * nrm c1 = (P + 1 + 1) * (P + 1 + 1) := by rw [← nrm_mul, ← hc1, nrm_Pi]
    rcases split_sq P hpr _ _ hdc with h1 | h1 | h1
    · refine Or.inr (eeuclid (Pi P) x y ((Ring19.ring19 LibInt.intR).mul (cj d) X) ((Ring19.ring19 LibInt.intR).mul (cj d) Y) ?_ h)
      rw [show (Ring19.ring19 LibInt.intR).add ((Ring19.ring19 LibInt.intR).mul ((Ring19.ring19 LibInt.intR).mul (cj d) X) (Pi P)) ((Ring19.ring19 LibInt.intR).mul ((Ring19.ring19 LibInt.intR).mul (cj d) Y) x)
          = (Ring19.ring19 LibInt.intR).mul (cj d) ((Ring19.ring19 LibInt.intR).add ((Ring19.ring19 LibInt.intR).mul X (Pi P)) ((Ring19.ring19 LibInt.intR).mul Y x)) by lib_ring,
        ← hd, (Ring19.ring19 LibInt.intR).mul_comm, unit_inv d h1]
    · refine Or.inl ⟨(Ring19.ring19 LibInt.intR).mul (cj c1) c2, ?_⟩
      have hd' : d = (Ring19.ring19 LibInt.intR).mul (Pi P) (cj c1) := by
        rw [hc1]
        calc d = (Ring19.ring19 LibInt.intR).mul d (Ring19.ring19 LibInt.intR).one := by lib_ring
          _ = _ := by rw [← unit_inv c1 h1]; lib_ring
      rw [hc2, hd']; lib_ring
    · exact (not_p P hc d h1).elim

theorem nat_pow2 (k : Nat) : (P + 1 + 1) ^ (2 * (k + 1)) = (P + 1 + 1) * (P + 1 + 1) * (P + 1 + 1) ^ (2 * k) := by
  rw [show 2 * (k + 1) = 2 * k + 1 + 1 by lib_nat]
  show (P + 1 + 1) ^ (2 * k) * (P + 1 + 1) * (P + 1 + 1) = _
  lib_nat

/-- **Factorisation above an inert prime.** -/
theorem factor_inert (hpr : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1) (hc : ∃ K, Int.ofNat (P + 1 + 1) = 19 * K + 2 ∨ Int.ofNat (P + 1 + 1) = 19 * K + 3 ∨ Int.ofNat (P + 1 + 1) = 19 * K + 8 ∨ Int.ofNat (P + 1 + 1) = 19 * K + 10 ∨ Int.ofNat (P + 1 + 1) = 19 * K + 12 ∨ Int.ofNat (P + 1 + 1) = 19 * K + 13 ∨ Int.ofNat (P + 1 + 1) = 19 * K + 14 ∨ Int.ofNat (P + 1 + 1) = 19 * K + 15 ∨ Int.ofNat (P + 1 + 1) = 19 * K + 18) : ∀ k (α : Int × Int),
    nrm α = (P + 1 + 1) ^ (2 * k) → ∃ u, nrm u = 1 ∧ α = (Ring19.ring19 LibInt.intR).mul u (pw (Ring19.ring19 LibInt.intR) (Pi P) k)
  | 0, α, h => ⟨α, h, by show α = (Ring19.ring19 LibInt.intR).mul α (Ring19.ring19 LibInt.intR).one; lib_ring⟩
  | k + 1, α, h => by
    have hdiv : Dvd' (Pi P) ((Ring19.ring19 LibInt.intR).mul α (cj α)) := by
      refine ⟨(Int.ofNat ((P + 1 + 1) * (P + 1 + 1) ^ (2 * k)), 0), ?_⟩
      rw [mul_cj, ← nrm_cast, h, nat_pow2]
      apply Prod.ext
      · show Int.ofNat ((P + 1 + 1) * (P + 1 + 1) * (P + 1 + 1) ^ (2 * k)) = Int.ofNat (P + 1 + 1) * Int.ofNat ((P + 1 + 1) * (P + 1 + 1) ^ (2 * k)) + -(0 * 0)
        show Int.ofNat (P + 1 + 1) * Int.ofNat (P + 1 + 1) * Int.ofNat ((P + 1 + 1) ^ (2 * k)) = _
        show _ = Int.ofNat (P + 1 + 1) * (Int.ofNat (P + 1 + 1) * Int.ofNat ((P + 1 + 1) ^ (2 * k))) + -(0 * 0)
        lib_int
      · show (0 : Int) = Int.ofNat (P + 1 + 1) * 0 + 0 * Int.ofNat ((P + 1 + 1) * (P + 1 + 1) ^ (2 * k)) + -(0 * 0); lib_int
    have cancel : ∀ β : Int × Int, nrm ((Ring19.ring19 LibInt.intR).mul (Pi P) β) = (P + 1 + 1) ^ (2 * (k + 1)) → nrm β = (P + 1 + 1) ^ (2 * k) := fun β hb => by
      rw [nrm_mul, nrm_Pi, nat_pow2] at hb
      exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)) hb
    have hβ : ∃ β, α = (Ring19.ring19 LibInt.intR).mul (Pi P) β := by
      cases inert_div P hpr hc α (cj α) hdiv with
      | inl hα => exact hα
      | inr hα =>
        obtain ⟨β, hβ⟩ := hα
        exact ⟨cj β, by rw [← cj_Pi P, ← cj_mul, ← hβ, cj_cj]⟩
    obtain ⟨β, hβ⟩ := hβ
    obtain ⟨u, hu, he⟩ := factor_inert hpr hc k β (cancel β (by rw [← hβ]; exact h))
    refine ⟨u, hu, ?_⟩
    rw [hβ, he]; show _ = (Ring19.ring19 LibInt.intR).mul u ((Ring19.ring19 LibInt.intR).mul (pw (Ring19.ring19 LibInt.intR) (Pi P) k) (Pi P)); lib_ring

def nPi : Int × Int := (-Int.ofNat (P + 1 + 1), 0)

theorem prim_nPi (hc : ∃ K, Int.ofNat (P + 1 + 1) = 19 * K + 2 ∨ Int.ofNat (P + 1 + 1) = 19 * K + 3 ∨ Int.ofNat (P + 1 + 1) = 19 * K + 8 ∨ Int.ofNat (P + 1 + 1) = 19 * K + 10 ∨ Int.ofNat (P + 1 + 1) = 19 * K + 12 ∨ Int.ofNat (P + 1 + 1) = 19 * K + 13 ∨ Int.ofNat (P + 1 + 1) = 19 * K + 14 ∨ Int.ofNat (P + 1 + 1) = 19 * K + 15 ∨ Int.ofNat (P + 1 + 1) = 19 * K + 18) : Prim19 (nPi P) := by
  obtain ⟨K, hK | hK | hK | hK | hK | hK | hK | hK | hK⟩ := hc
  · exact ⟨-K + -1, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by show -Int.ofNat (P + 1 + 1) + 10 * 0 = _; rw [hK]; lib_int)))))))))⟩
  · exact ⟨-K + -1, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by show -Int.ofNat (P + 1 + 1) + 10 * 0 = _; rw [hK]; lib_int)))))))))⟩
  · exact ⟨-K + -1, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by show -Int.ofNat (P + 1 + 1) + 10 * 0 = _; rw [hK]; lib_int))))))))⟩
  · exact ⟨-K + -1, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by show -Int.ofNat (P + 1 + 1) + 10 * 0 = _; rw [hK]; lib_int)))))))⟩
  · exact ⟨-K + -1, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by show -Int.ofNat (P + 1 + 1) + 10 * 0 = _; rw [hK]; lib_int))))))⟩
  · exact ⟨-K + -1, (Or.inr (Or.inr (Or.inr (Or.inl (by show -Int.ofNat (P + 1 + 1) + 10 * 0 = _; rw [hK]; lib_int)))))⟩
  · exact ⟨-K + -1, (Or.inr (Or.inr (Or.inl (by show -Int.ofNat (P + 1 + 1) + 10 * 0 = _; rw [hK]; lib_int))))⟩
  · exact ⟨-K + -1, (Or.inr (Or.inl (by show -Int.ofNat (P + 1 + 1) + 10 * 0 = _; rw [hK]; lib_int)))⟩
  · exact ⟨-K + -1, (Or.inl (by show -Int.ofNat (P + 1 + 1) + 10 * 0 = _; rw [hK]; lib_int))⟩

theorem pw_neg (k : Nat) : pw (Ring19.ring19 LibInt.intR) (Pi P) k =
    (Ring19.ring19 LibInt.intR).mul (pw (Ring19.ring19 LibInt.intR) ((Ring19.ring19 LibInt.intR).neg (Ring19.ring19 LibInt.intR).one) k) (pw (Ring19.ring19 LibInt.intR) (nPi P) k) := by
  rw [← Frobenius.pw_mul]
  congr 1
  apply Prod.ext
  · show Int.ofNat (P + 1 + 1) = -1 * -Int.ofNat (P + 1 + 1) + -(-0 * 0 + -0 * 0 + -0 * 0 + -0 * 0 + -0 * 0); lib_int
  · show (0 : Int) = -1 * 0 + -0 * -Int.ofNat (P + 1 + 1) + -0 * 0; lib_int

theorem nrm_neg_one_pw : ∀ k, nrm (pw (Ring19.ring19 LibInt.intR) ((Ring19.ring19 LibInt.intR).neg (Ring19.ring19 LibInt.intR).one) k) = 1
  | 0 => rfl
  | k + 1 => by
    show nrm ((Ring19.ring19 LibInt.intR).mul _ _) = 1
    rw [nrm_mul, nrm_neg_one_pw k]; rfl

/-- **The primary elements of norm p^(2k) are (−p)^k.** -/
theorem prim_inert (hpr : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1) (hc : ∃ K, Int.ofNat (P + 1 + 1) = 19 * K + 2 ∨ Int.ofNat (P + 1 + 1) = 19 * K + 3 ∨ Int.ofNat (P + 1 + 1) = 19 * K + 8 ∨ Int.ofNat (P + 1 + 1) = 19 * K + 10 ∨ Int.ofNat (P + 1 + 1) = 19 * K + 12 ∨ Int.ofNat (P + 1 + 1) = 19 * K + 13 ∨ Int.ofNat (P + 1 + 1) = 19 * K + 14 ∨ Int.ofNat (P + 1 + 1) = 19 * K + 15 ∨ Int.ofNat (P + 1 + 1) = 19 * K + 18) (k : Nat) (α : Int × Int)
    (hα : nrm α = (P + 1 + 1) ^ (2 * k)) (pα : Prim19 α) : α = pw (Ring19.ring19 LibInt.intR) (nPi P) k := by
  obtain ⟨u, hu, he⟩ := factor_inert P hpr hc k α hα
  rw [pw_neg] at he
  generalize hv : (Ring19.ring19 LibInt.intR).mul u (pw (Ring19.ring19 LibInt.intR) ((Ring19.ring19 LibInt.intR).neg (Ring19.ring19 LibInt.intR).one) k) = v
  have he' : α = (Ring19.ring19 LibInt.intR).mul v (pw (Ring19.ring19 LibInt.intR) (nPi P) k) := by
    rw [he, ← hv]; lib_ring
  have hv1 : nrm v = 1 := by rw [← hv, nrm_mul, hu, nrm_neg_one_pw]
  have v1 := unit_one v _ (nrm_one_eq v hv1) (prim19_pow _ (prim_nPi P hc) k) (by rw [← he']; exact pα)
  rw [he', v1]; lib_ring

theorem nrm_nPi : nrm (nPi P) = (P + 1 + 1) * (P + 1 + 1) := by
  apply Int.ofNat.inj; rw [nrm_cast]
  show -Int.ofNat (P + 1 + 1) * -Int.ofNat (P + 1 + 1) + -Int.ofNat (P + 1 + 1) * 0 + 5 * (0 * 0) = Int.ofNat (P + 1 + 1) * Int.ofNat (P + 1 + 1)
  lib_int

theorem nrm_nPi_pw (k : Nat) : nrm (pw (Ring19.ring19 LibInt.intR) (nPi P) k) = (P + 1 + 1) ^ (2 * k) := by
  rw [HeckePrime19.nrm_pw, nrm_nPi]
  induction k with
  | zero => rfl
  | succ k ih =>
    show ((P + 1 + 1) * (P + 1 + 1)) ^ k * ((P + 1 + 1) * (P + 1 + 1)) = _
    rw [ih, nat_pow2]; lib_nat

/-- **c_W(p^(2k)) = W((−p)^k)** at an inert prime. -/
theorem cw19_even (W : Int × Int → Int × Int) (hpr : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1) (hc : ∃ K, Int.ofNat (P + 1 + 1) = 19 * K + 2 ∨ Int.ofNat (P + 1 + 1) = 19 * K + 3 ∨ Int.ofNat (P + 1 + 1) = 19 * K + 8 ∨ Int.ofNat (P + 1 + 1) = 19 * K + 10 ∨ Int.ofNat (P + 1 + 1) = 19 * K + 12 ∨ Int.ofNat (P + 1 + 1) = 19 * K + 13 ∨ Int.ofNat (P + 1 + 1) = 19 * K + 14 ∨ Int.ofNat (P + 1 + 1) = 19 * K + 15 ∨ Int.ofNat (P + 1 + 1) = 19 * K + 18) (k : Nat) :
    cw19 W ((P + 1 + 1) ^ (2 * k)) = W (pw (Ring19.ring19 LibInt.intR) (nPi P) k) := by
  have hPD : PD19 ((P + 1 + 1) ^ (2 * k)) (pw (Ring19.ring19 LibInt.intR) (nPi P) k) :=
    ⟨by rw [← nrm_cast, nrm_nPi_pw], prim19_pow _ (prim_nPi P hc) k⟩
  unfold cw19
  rw [sumK_ext (Ring19.ring19 LibInt.intR) _ (fun z => (Ring19.ring19 LibInt.intR).mul (delta (Ring19.ring19 LibInt.intR) z (pw (Ring19.ring19 LibInt.intR) (nPi P) k)) (W z)) (fun z => by
    by_cases hz : PD19 ((P + 1 + 1) ^ (2 * k)) z
    · have e := prim_inert P hpr hc k z (Int.ofNat.inj (by rw [nrm_cast, hz.1])) hz.2
      rw [I19_pos _ _ hz]; unfold delta; rw [ite_pos' _ _ e]
    · rw [I19_neg _ _ hz]; unfold delta
      rw [ite_neg' _ _ (fun e => hz (by rw [e]; exact hPD))])]
  have hb := abs_le19 _ _ hPD.1
  exact HeckeMult.pick_box (Ring19.ring19 LibInt.intR) W _ _ hb.1 hb.2

set_option maxHeartbeats 0 in
theorem sq19 (Y L : Int) (hL : Y = 19 * L + 2 ∨ Y = 19 * L + 3 ∨ Y = 19 * L + 8 ∨ Y = 19 * L + 10 ∨ Y = 19 * L + 12 ∨ Y = 19 * L + 13 ∨ Y = 19 * L + 14 ∨ Y = 19 * L + 15 ∨ Y = 19 * L + 18) : ∃ M : Int, Y * Y = 19 * M + 1 ∨ Y * Y = 19 * M + 4 ∨ Y * Y = 19 * M + 5 ∨ Y * Y = 19 * M + 6 ∨ Y * Y = 19 * M + 7 ∨ Y * Y = 19 * M + 9 ∨ Y * Y = 19 * M + 11 ∨ Y * Y = 19 * M + 16 ∨ Y * Y = 19 * M + 17 := by
  rcases hL with hL | hL | hL | hL | hL | hL | hL | hL | hL
  · exact ⟨19 * L * L + L * 2 + 2 * L + 0, (Or.inr (Or.inl (by rw [prod19 Y Y L L 2 2 hL hL]; generalize 19 * L * L + L * 2 + 2 * L = X; lib_int)))⟩
  · exact ⟨19 * L * L + L * 3 + 3 * L + 0, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [prod19 Y Y L L 3 3 hL hL]; generalize 19 * L * L + L * 3 + 3 * L = X; lib_int)))))))⟩
  · exact ⟨19 * L * L + L * 8 + 8 * L + 3, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [prod19 Y Y L L 8 8 hL hL]; generalize 19 * L * L + L * 8 + 8 * L = X; lib_int))))))⟩
  · exact ⟨19 * L * L + L * 10 + 10 * L + 5, (Or.inr (Or.inr (Or.inl (by rw [prod19 Y Y L L 10 10 hL hL]; generalize 19 * L * L + L * 10 + 10 * L = X; lib_int))))⟩
  · exact ⟨19 * L * L + L * 12 + 12 * L + 7, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [prod19 Y Y L L 12 12 hL hL]; generalize 19 * L * L + L * 12 + 12 * L = X; lib_int))))))))⟩
  · exact ⟨19 * L * L + L * 13 + 13 * L + 8, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [prod19 Y Y L L 13 13 hL hL]; generalize 19 * L * L + L * 13 + 13 * L = X; lib_int)))))))))⟩
  · exact ⟨19 * L * L + L * 14 + 14 * L + 10, (Or.inr (Or.inr (Or.inr (Or.inl (by rw [prod19 Y Y L L 14 14 hL hL]; generalize 19 * L * L + L * 14 + 14 * L = X; lib_int)))))⟩
  · exact ⟨19 * L * L + L * 15 + 15 * L + 11, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [prod19 Y Y L L 15 15 hL hL]; generalize 19 * L * L + L * 15 + 15 * L = X; lib_int)))))))))⟩
  · exact ⟨19 * L * L + L * 18 + 18 * L + 17, (Or.inl (by rw [prod19 Y Y L L 18 18 hL hL]; generalize 19 * L * L + L * 18 + 18 * L = X; lib_int))⟩

set_option maxHeartbeats 0 in
theorem step19_0 (X K M Z : Int) (hK : X = 19 * K + 2) (hM : Z = 19 * M + 1 ∨ Z = 19 * M + 4 ∨ Z = 19 * M + 5 ∨ Z = 19 * M + 6 ∨ Z = 19 * M + 7 ∨ Z = 19 * M + 9 ∨ Z = 19 * M + 11 ∨ Z = 19 * M + 16 ∨ Z = 19 * M + 17) :
    ∃ W : Int, X * Z = 19 * W + 2 ∨ X * Z = 19 * W + 3 ∨ X * Z = 19 * W + 8 ∨ X * Z = 19 * W + 10 ∨ X * Z = 19 * W + 12 ∨ X * Z = 19 * W + 13 ∨ X * Z = 19 * W + 14 ∨ X * Z = 19 * W + 15 ∨ X * Z = 19 * W + 18 := by
  rcases hM with hM | hM | hM | hM | hM | hM | hM | hM | hM
  · exact ⟨19 * K * M + K * 1 + 2 * M + 0, (Or.inl (by rw [prod19 X Z K M 2 1 hK hM]; generalize 19 * K * M + K * 1 + 2 * M = Q; lib_int))⟩
  · exact ⟨19 * K * M + K * 4 + 2 * M + 0, (Or.inr (Or.inr (Or.inl (by rw [prod19 X Z K M 2 4 hK hM]; generalize 19 * K * M + K * 4 + 2 * M = Q; lib_int))))⟩
  · exact ⟨19 * K * M + K * 5 + 2 * M + 0, (Or.inr (Or.inr (Or.inr (Or.inl (by rw [prod19 X Z K M 2 5 hK hM]; generalize 19 * K * M + K * 5 + 2 * M = Q; lib_int)))))⟩
  · exact ⟨19 * K * M + K * 6 + 2 * M + 0, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [prod19 X Z K M 2 6 hK hM]; generalize 19 * K * M + K * 6 + 2 * M = Q; lib_int))))))⟩
  · exact ⟨19 * K * M + K * 7 + 2 * M + 0, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [prod19 X Z K M 2 7 hK hM]; generalize 19 * K * M + K * 7 + 2 * M = Q; lib_int))))))))⟩
  · exact ⟨19 * K * M + K * 9 + 2 * M + 0, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [prod19 X Z K M 2 9 hK hM]; generalize 19 * K * M + K * 9 + 2 * M = Q; lib_int)))))))))⟩
  · exact ⟨19 * K * M + K * 11 + 2 * M + 1, (Or.inr (Or.inl (by rw [prod19 X Z K M 2 11 hK hM]; generalize 19 * K * M + K * 11 + 2 * M = Q; lib_int)))⟩
  · exact ⟨19 * K * M + K * 16 + 2 * M + 1, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [prod19 X Z K M 2 16 hK hM]; generalize 19 * K * M + K * 16 + 2 * M = Q; lib_int)))))))⟩
  · exact ⟨19 * K * M + K * 17 + 2 * M + 1, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [prod19 X Z K M 2 17 hK hM]; generalize 19 * K * M + K * 17 + 2 * M = Q; lib_int)))))))))⟩

set_option maxHeartbeats 0 in
theorem step19_1 (X K M Z : Int) (hK : X = 19 * K + 3) (hM : Z = 19 * M + 1 ∨ Z = 19 * M + 4 ∨ Z = 19 * M + 5 ∨ Z = 19 * M + 6 ∨ Z = 19 * M + 7 ∨ Z = 19 * M + 9 ∨ Z = 19 * M + 11 ∨ Z = 19 * M + 16 ∨ Z = 19 * M + 17) :
    ∃ W : Int, X * Z = 19 * W + 2 ∨ X * Z = 19 * W + 3 ∨ X * Z = 19 * W + 8 ∨ X * Z = 19 * W + 10 ∨ X * Z = 19 * W + 12 ∨ X * Z = 19 * W + 13 ∨ X * Z = 19 * W + 14 ∨ X * Z = 19 * W + 15 ∨ X * Z = 19 * W + 18 := by
  rcases hM with hM | hM | hM | hM | hM | hM | hM | hM | hM
  · exact ⟨19 * K * M + K * 1 + 3 * M + 0, (Or.inr (Or.inl (by rw [prod19 X Z K M 3 1 hK hM]; generalize 19 * K * M + K * 1 + 3 * M = Q; lib_int)))⟩
  · exact ⟨19 * K * M + K * 4 + 3 * M + 0, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [prod19 X Z K M 3 4 hK hM]; generalize 19 * K * M + K * 4 + 3 * M = Q; lib_int))))))⟩
  · exact ⟨19 * K * M + K * 5 + 3 * M + 0, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [prod19 X Z K M 3 5 hK hM]; generalize 19 * K * M + K * 5 + 3 * M = Q; lib_int)))))))))⟩
  · exact ⟨19 * K * M + K * 6 + 3 * M + 0, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [prod19 X Z K M 3 6 hK hM]; generalize 19 * K * M + K * 6 + 3 * M = Q; lib_int)))))))))⟩
  · exact ⟨19 * K * M + K * 7 + 3 * M + 1, (Or.inl (by rw [prod19 X Z K M 3 7 hK hM]; generalize 19 * K * M + K * 7 + 3 * M = Q; lib_int))⟩
  · exact ⟨19 * K * M + K * 9 + 3 * M + 1, (Or.inr (Or.inr (Or.inl (by rw [prod19 X Z K M 3 9 hK hM]; generalize 19 * K * M + K * 9 + 3 * M = Q; lib_int))))⟩
  · exact ⟨19 * K * M + K * 11 + 3 * M + 1, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [prod19 X Z K M 3 11 hK hM]; generalize 19 * K * M + K * 11 + 3 * M = Q; lib_int))))))))⟩
  · exact ⟨19 * K * M + K * 16 + 3 * M + 2, (Or.inr (Or.inr (Or.inr (Or.inl (by rw [prod19 X Z K M 3 16 hK hM]; generalize 19 * K * M + K * 16 + 3 * M = Q; lib_int)))))⟩
  · exact ⟨19 * K * M + K * 17 + 3 * M + 2, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [prod19 X Z K M 3 17 hK hM]; generalize 19 * K * M + K * 17 + 3 * M = Q; lib_int)))))))⟩

set_option maxHeartbeats 0 in
theorem step19_2 (X K M Z : Int) (hK : X = 19 * K + 8) (hM : Z = 19 * M + 1 ∨ Z = 19 * M + 4 ∨ Z = 19 * M + 5 ∨ Z = 19 * M + 6 ∨ Z = 19 * M + 7 ∨ Z = 19 * M + 9 ∨ Z = 19 * M + 11 ∨ Z = 19 * M + 16 ∨ Z = 19 * M + 17) :
    ∃ W : Int, X * Z = 19 * W + 2 ∨ X * Z = 19 * W + 3 ∨ X * Z = 19 * W + 8 ∨ X * Z = 19 * W + 10 ∨ X * Z = 19 * W + 12 ∨ X * Z = 19 * W + 13 ∨ X * Z = 19 * W + 14 ∨ X * Z = 19 * W + 15 ∨ X * Z = 19 * W + 18 := by
  rcases hM with hM | hM | hM | hM | hM | hM | hM | hM | hM
  · exact ⟨19 * K * M + K * 1 + 8 * M + 0, (Or.inr (Or.inr (Or.inl (by rw [prod19 X Z K M 8 1 hK hM]; generalize 19 * K * M + K * 1 + 8 * M = Q; lib_int))))⟩
  · exact ⟨19 * K * M + K * 4 + 8 * M + 1, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [prod19 X Z K M 8 4 hK hM]; generalize 19 * K * M + K * 4 + 8 * M = Q; lib_int)))))))⟩
  · exact ⟨19 * K * M + K * 5 + 8 * M + 2, (Or.inl (by rw [prod19 X Z K M 8 5 hK hM]; generalize 19 * K * M + K * 5 + 8 * M = Q; lib_int))⟩
  · exact ⟨19 * K * M + K * 6 + 8 * M + 2, (Or.inr (Or.inr (Or.inr (Or.inl (by rw [prod19 X Z K M 8 6 hK hM]; generalize 19 * K * M + K * 6 + 8 * M = Q; lib_int)))))⟩
  · exact ⟨19 * K * M + K * 7 + 8 * M + 2, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [prod19 X Z K M 8 7 hK hM]; generalize 19 * K * M + K * 7 + 8 * M = Q; lib_int)))))))))⟩
  · exact ⟨19 * K * M + K * 9 + 8 * M + 3, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [prod19 X Z K M 8 9 hK hM]; generalize 19 * K * M + K * 9 + 8 * M = Q; lib_int)))))))))⟩
  · exact ⟨19 * K * M + K * 11 + 8 * M + 4, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [prod19 X Z K M 8 11 hK hM]; generalize 19 * K * M + K * 11 + 8 * M = Q; lib_int))))))⟩
  · exact ⟨19 * K * M + K * 16 + 8 * M + 6, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [prod19 X Z K M 8 16 hK hM]; generalize 19 * K * M + K * 16 + 8 * M = Q; lib_int))))))))⟩
  · exact ⟨19 * K * M + K * 17 + 8 * M + 7, (Or.inr (Or.inl (by rw [prod19 X Z K M 8 17 hK hM]; generalize 19 * K * M + K * 17 + 8 * M = Q; lib_int)))⟩

set_option maxHeartbeats 0 in
theorem step19_3 (X K M Z : Int) (hK : X = 19 * K + 10) (hM : Z = 19 * M + 1 ∨ Z = 19 * M + 4 ∨ Z = 19 * M + 5 ∨ Z = 19 * M + 6 ∨ Z = 19 * M + 7 ∨ Z = 19 * M + 9 ∨ Z = 19 * M + 11 ∨ Z = 19 * M + 16 ∨ Z = 19 * M + 17) :
    ∃ W : Int, X * Z = 19 * W + 2 ∨ X * Z = 19 * W + 3 ∨ X * Z = 19 * W + 8 ∨ X * Z = 19 * W + 10 ∨ X * Z = 19 * W + 12 ∨ X * Z = 19 * W + 13 ∨ X * Z = 19 * W + 14 ∨ X * Z = 19 * W + 15 ∨ X * Z = 19 * W + 18 := by
  rcases hM with hM | hM | hM | hM | hM | hM | hM | hM | hM
  · exact ⟨19 * K * M + K * 1 + 10 * M + 0, (Or.inr (Or.inr (Or.inr (Or.inl (by rw [prod19 X Z K M 10 1 hK hM]; generalize 19 * K * M + K * 1 + 10 * M = Q; lib_int)))))⟩
  · exact ⟨19 * K * M + K * 4 + 10 * M + 2, (Or.inl (by rw [prod19 X Z K M 10 4 hK hM]; generalize 19 * K * M + K * 4 + 10 * M = Q; lib_int))⟩
  · exact ⟨19 * K * M + K * 5 + 10 * M + 2, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [prod19 X Z K M 10 5 hK hM]; generalize 19 * K * M + K * 5 + 10 * M = Q; lib_int))))))⟩
  · exact ⟨19 * K * M + K * 6 + 10 * M + 3, (Or.inr (Or.inl (by rw [prod19 X Z K M 10 6 hK hM]; generalize 19 * K * M + K * 6 + 10 * M = Q; lib_int)))⟩
  · exact ⟨19 * K * M + K * 7 + 10 * M + 3, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [prod19 X Z K M 10 7 hK hM]; generalize 19 * K * M + K * 7 + 10 * M = Q; lib_int)))))))⟩
  · exact ⟨19 * K * M + K * 9 + 10 * M + 4, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [prod19 X Z K M 10 9 hK hM]; generalize 19 * K * M + K * 9 + 10 * M = Q; lib_int))))))))⟩
  · exact ⟨19 * K * M + K * 11 + 10 * M + 5, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [prod19 X Z K M 10 11 hK hM]; generalize 19 * K * M + K * 11 + 10 * M = Q; lib_int)))))))))⟩
  · exact ⟨19 * K * M + K * 16 + 10 * M + 8, (Or.inr (Or.inr (Or.inl (by rw [prod19 X Z K M 10 16 hK hM]; generalize 19 * K * M + K * 16 + 10 * M = Q; lib_int))))⟩
  · exact ⟨19 * K * M + K * 17 + 10 * M + 8, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [prod19 X Z K M 10 17 hK hM]; generalize 19 * K * M + K * 17 + 10 * M = Q; lib_int)))))))))⟩

set_option maxHeartbeats 0 in
theorem step19_4 (X K M Z : Int) (hK : X = 19 * K + 12) (hM : Z = 19 * M + 1 ∨ Z = 19 * M + 4 ∨ Z = 19 * M + 5 ∨ Z = 19 * M + 6 ∨ Z = 19 * M + 7 ∨ Z = 19 * M + 9 ∨ Z = 19 * M + 11 ∨ Z = 19 * M + 16 ∨ Z = 19 * M + 17) :
    ∃ W : Int, X * Z = 19 * W + 2 ∨ X * Z = 19 * W + 3 ∨ X * Z = 19 * W + 8 ∨ X * Z = 19 * W + 10 ∨ X * Z = 19 * W + 12 ∨ X * Z = 19 * W + 13 ∨ X * Z = 19 * W + 14 ∨ X * Z = 19 * W + 15 ∨ X * Z = 19 * W + 18 := by
  rcases hM with hM | hM | hM | hM | hM | hM | hM | hM | hM
  · exact ⟨19 * K * M + K * 1 + 12 * M + 0, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [prod19 X Z K M 12 1 hK hM]; generalize 19 * K * M + K * 1 + 12 * M = Q; lib_int))))))⟩
  · exact ⟨19 * K * M + K * 4 + 12 * M + 2, (Or.inr (Or.inr (Or.inr (Or.inl (by rw [prod19 X Z K M 12 4 hK hM]; generalize 19 * K * M + K * 4 + 12 * M = Q; lib_int)))))⟩
  · exact ⟨19 * K * M + K * 5 + 12 * M + 3, (Or.inr (Or.inl (by rw [prod19 X Z K M 12 5 hK hM]; generalize 19 * K * M + K * 5 + 12 * M = Q; lib_int)))⟩
  · exact ⟨19 * K * M + K * 6 + 12 * M + 3, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [prod19 X Z K M 12 6 hK hM]; generalize 19 * K * M + K * 6 + 12 * M = Q; lib_int)))))))))⟩
  · exact ⟨19 * K * M + K * 7 + 12 * M + 4, (Or.inr (Or.inr (Or.inl (by rw [prod19 X Z K M 12 7 hK hM]; generalize 19 * K * M + K * 7 + 12 * M = Q; lib_int))))⟩
  · exact ⟨19 * K * M + K * 9 + 12 * M + 5, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [prod19 X Z K M 12 9 hK hM]; generalize 19 * K * M + K * 9 + 12 * M = Q; lib_int)))))))⟩
  · exact ⟨19 * K * M + K * 11 + 12 * M + 6, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [prod19 X Z K M 12 11 hK hM]; generalize 19 * K * M + K * 11 + 12 * M = Q; lib_int)))))))))⟩
  · exact ⟨19 * K * M + K * 16 + 12 * M + 10, (Or.inl (by rw [prod19 X Z K M 12 16 hK hM]; generalize 19 * K * M + K * 16 + 12 * M = Q; lib_int))⟩
  · exact ⟨19 * K * M + K * 17 + 12 * M + 10, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [prod19 X Z K M 12 17 hK hM]; generalize 19 * K * M + K * 17 + 12 * M = Q; lib_int))))))))⟩

set_option maxHeartbeats 0 in
theorem step19_5 (X K M Z : Int) (hK : X = 19 * K + 13) (hM : Z = 19 * M + 1 ∨ Z = 19 * M + 4 ∨ Z = 19 * M + 5 ∨ Z = 19 * M + 6 ∨ Z = 19 * M + 7 ∨ Z = 19 * M + 9 ∨ Z = 19 * M + 11 ∨ Z = 19 * M + 16 ∨ Z = 19 * M + 17) :
    ∃ W : Int, X * Z = 19 * W + 2 ∨ X * Z = 19 * W + 3 ∨ X * Z = 19 * W + 8 ∨ X * Z = 19 * W + 10 ∨ X * Z = 19 * W + 12 ∨ X * Z = 19 * W + 13 ∨ X * Z = 19 * W + 14 ∨ X * Z = 19 * W + 15 ∨ X * Z = 19 * W + 18 := by
  rcases hM with hM | hM | hM | hM | hM | hM | hM | hM | hM
  · exact ⟨19 * K * M + K * 1 + 13 * M + 0, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [prod19 X Z K M 13 1 hK hM]; generalize 19 * K * M + K * 1 + 13 * M = Q; lib_int)))))))⟩
  · exact ⟨19 * K * M + K * 4 + 13 * M + 2, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [prod19 X Z K M 13 4 hK hM]; generalize 19 * K * M + K * 4 + 13 * M = Q; lib_int))))))))⟩
  · exact ⟨19 * K * M + K * 5 + 13 * M + 3, (Or.inr (Or.inr (Or.inl (by rw [prod19 X Z K M 13 5 hK hM]; generalize 19 * K * M + K * 5 + 13 * M = Q; lib_int))))⟩
  · exact ⟨19 * K * M + K * 6 + 13 * M + 4, (Or.inl (by rw [prod19 X Z K M 13 6 hK hM]; generalize 19 * K * M + K * 6 + 13 * M = Q; lib_int))⟩
  · exact ⟨19 * K * M + K * 7 + 13 * M + 4, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [prod19 X Z K M 13 7 hK hM]; generalize 19 * K * M + K * 7 + 13 * M = Q; lib_int)))))))))⟩
  · exact ⟨19 * K * M + K * 9 + 13 * M + 6, (Or.inr (Or.inl (by rw [prod19 X Z K M 13 9 hK hM]; generalize 19 * K * M + K * 9 + 13 * M = Q; lib_int)))⟩
  · exact ⟨19 * K * M + K * 11 + 13 * M + 7, (Or.inr (Or.inr (Or.inr (Or.inl (by rw [prod19 X Z K M 13 11 hK hM]; generalize 19 * K * M + K * 11 + 13 * M = Q; lib_int)))))⟩
  · exact ⟨19 * K * M + K * 16 + 13 * M + 10, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [prod19 X Z K M 13 16 hK hM]; generalize 19 * K * M + K * 16 + 13 * M = Q; lib_int)))))))))⟩
  · exact ⟨19 * K * M + K * 17 + 13 * M + 11, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [prod19 X Z K M 13 17 hK hM]; generalize 19 * K * M + K * 17 + 13 * M = Q; lib_int))))))⟩

set_option maxHeartbeats 0 in
theorem step19_6 (X K M Z : Int) (hK : X = 19 * K + 14) (hM : Z = 19 * M + 1 ∨ Z = 19 * M + 4 ∨ Z = 19 * M + 5 ∨ Z = 19 * M + 6 ∨ Z = 19 * M + 7 ∨ Z = 19 * M + 9 ∨ Z = 19 * M + 11 ∨ Z = 19 * M + 16 ∨ Z = 19 * M + 17) :
    ∃ W : Int, X * Z = 19 * W + 2 ∨ X * Z = 19 * W + 3 ∨ X * Z = 19 * W + 8 ∨ X * Z = 19 * W + 10 ∨ X * Z = 19 * W + 12 ∨ X * Z = 19 * W + 13 ∨ X * Z = 19 * W + 14 ∨ X * Z = 19 * W + 15 ∨ X * Z = 19 * W + 18 := by
  rcases hM with hM | hM | hM | hM | hM | hM | hM | hM | hM
  · exact ⟨19 * K * M + K * 1 + 14 * M + 0, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [prod19 X Z K M 14 1 hK hM]; generalize 19 * K * M + K * 1 + 14 * M = Q; lib_int))))))))⟩
  · exact ⟨19 * K * M + K * 4 + 14 * M + 2, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [prod19 X Z K M 14 4 hK hM]; generalize 19 * K * M + K * 4 + 14 * M = Q; lib_int)))))))))⟩
  · exact ⟨19 * K * M + K * 5 + 14 * M + 3, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [prod19 X Z K M 14 5 hK hM]; generalize 19 * K * M + K * 5 + 14 * M = Q; lib_int)))))))⟩
  · exact ⟨19 * K * M + K * 6 + 14 * M + 4, (Or.inr (Or.inr (Or.inl (by rw [prod19 X Z K M 14 6 hK hM]; generalize 19 * K * M + K * 6 + 14 * M = Q; lib_int))))⟩
  · exact ⟨19 * K * M + K * 7 + 14 * M + 5, (Or.inr (Or.inl (by rw [prod19 X Z K M 14 7 hK hM]; generalize 19 * K * M + K * 7 + 14 * M = Q; lib_int)))⟩
  · exact ⟨19 * K * M + K * 9 + 14 * M + 6, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [prod19 X Z K M 14 9 hK hM]; generalize 19 * K * M + K * 9 + 14 * M = Q; lib_int))))))⟩
  · exact ⟨19 * K * M + K * 11 + 14 * M + 8, (Or.inl (by rw [prod19 X Z K M 14 11 hK hM]; generalize 19 * K * M + K * 11 + 14 * M = Q; lib_int))⟩
  · exact ⟨19 * K * M + K * 16 + 14 * M + 11, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [prod19 X Z K M 14 16 hK hM]; generalize 19 * K * M + K * 16 + 14 * M = Q; lib_int)))))))))⟩
  · exact ⟨19 * K * M + K * 17 + 14 * M + 12, (Or.inr (Or.inr (Or.inr (Or.inl (by rw [prod19 X Z K M 14 17 hK hM]; generalize 19 * K * M + K * 17 + 14 * M = Q; lib_int)))))⟩

set_option maxHeartbeats 0 in
theorem step19_7 (X K M Z : Int) (hK : X = 19 * K + 15) (hM : Z = 19 * M + 1 ∨ Z = 19 * M + 4 ∨ Z = 19 * M + 5 ∨ Z = 19 * M + 6 ∨ Z = 19 * M + 7 ∨ Z = 19 * M + 9 ∨ Z = 19 * M + 11 ∨ Z = 19 * M + 16 ∨ Z = 19 * M + 17) :
    ∃ W : Int, X * Z = 19 * W + 2 ∨ X * Z = 19 * W + 3 ∨ X * Z = 19 * W + 8 ∨ X * Z = 19 * W + 10 ∨ X * Z = 19 * W + 12 ∨ X * Z = 19 * W + 13 ∨ X * Z = 19 * W + 14 ∨ X * Z = 19 * W + 15 ∨ X * Z = 19 * W + 18 := by
  rcases hM with hM | hM | hM | hM | hM | hM | hM | hM | hM
  · exact ⟨19 * K * M + K * 1 + 15 * M + 0, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [prod19 X Z K M 15 1 hK hM]; generalize 19 * K * M + K * 1 + 15 * M = Q; lib_int)))))))))⟩
  · exact ⟨19 * K * M + K * 4 + 15 * M + 3, (Or.inr (Or.inl (by rw [prod19 X Z K M 15 4 hK hM]; generalize 19 * K * M + K * 4 + 15 * M = Q; lib_int)))⟩
  · exact ⟨19 * K * M + K * 5 + 15 * M + 3, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [prod19 X Z K M 15 5 hK hM]; generalize 19 * K * M + K * 5 + 15 * M = Q; lib_int)))))))))⟩
  · exact ⟨19 * K * M + K * 6 + 15 * M + 4, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [prod19 X Z K M 15 6 hK hM]; generalize 19 * K * M + K * 6 + 15 * M = Q; lib_int))))))))⟩
  · exact ⟨19 * K * M + K * 7 + 15 * M + 5, (Or.inr (Or.inr (Or.inr (Or.inl (by rw [prod19 X Z K M 15 7 hK hM]; generalize 19 * K * M + K * 7 + 15 * M = Q; lib_int)))))⟩
  · exact ⟨19 * K * M + K * 9 + 15 * M + 7, (Or.inl (by rw [prod19 X Z K M 15 9 hK hM]; generalize 19 * K * M + K * 9 + 15 * M = Q; lib_int))⟩
  · exact ⟨19 * K * M + K * 11 + 15 * M + 8, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [prod19 X Z K M 15 11 hK hM]; generalize 19 * K * M + K * 11 + 15 * M = Q; lib_int)))))))⟩
  · exact ⟨19 * K * M + K * 16 + 15 * M + 12, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [prod19 X Z K M 15 16 hK hM]; generalize 19 * K * M + K * 16 + 15 * M = Q; lib_int))))))⟩
  · exact ⟨19 * K * M + K * 17 + 15 * M + 13, (Or.inr (Or.inr (Or.inl (by rw [prod19 X Z K M 15 17 hK hM]; generalize 19 * K * M + K * 17 + 15 * M = Q; lib_int))))⟩

set_option maxHeartbeats 0 in
theorem step19_8 (X K M Z : Int) (hK : X = 19 * K + 18) (hM : Z = 19 * M + 1 ∨ Z = 19 * M + 4 ∨ Z = 19 * M + 5 ∨ Z = 19 * M + 6 ∨ Z = 19 * M + 7 ∨ Z = 19 * M + 9 ∨ Z = 19 * M + 11 ∨ Z = 19 * M + 16 ∨ Z = 19 * M + 17) :
    ∃ W : Int, X * Z = 19 * W + 2 ∨ X * Z = 19 * W + 3 ∨ X * Z = 19 * W + 8 ∨ X * Z = 19 * W + 10 ∨ X * Z = 19 * W + 12 ∨ X * Z = 19 * W + 13 ∨ X * Z = 19 * W + 14 ∨ X * Z = 19 * W + 15 ∨ X * Z = 19 * W + 18 := by
  rcases hM with hM | hM | hM | hM | hM | hM | hM | hM | hM
  · exact ⟨19 * K * M + K * 1 + 18 * M + 0, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [prod19 X Z K M 18 1 hK hM]; generalize 19 * K * M + K * 1 + 18 * M = Q; lib_int)))))))))⟩
  · exact ⟨19 * K * M + K * 4 + 18 * M + 3, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [prod19 X Z K M 18 4 hK hM]; generalize 19 * K * M + K * 4 + 18 * M = Q; lib_int)))))))))⟩
  · exact ⟨19 * K * M + K * 5 + 18 * M + 4, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [prod19 X Z K M 18 5 hK hM]; generalize 19 * K * M + K * 5 + 18 * M = Q; lib_int))))))))⟩
  · exact ⟨19 * K * M + K * 6 + 18 * M + 5, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [prod19 X Z K M 18 6 hK hM]; generalize 19 * K * M + K * 6 + 18 * M = Q; lib_int)))))))⟩
  · exact ⟨19 * K * M + K * 7 + 18 * M + 6, (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [prod19 X Z K M 18 7 hK hM]; generalize 19 * K * M + K * 7 + 18 * M = Q; lib_int))))))⟩
  · exact ⟨19 * K * M + K * 9 + 18 * M + 8, (Or.inr (Or.inr (Or.inr (Or.inl (by rw [prod19 X Z K M 18 9 hK hM]; generalize 19 * K * M + K * 9 + 18 * M = Q; lib_int)))))⟩
  · exact ⟨19 * K * M + K * 11 + 18 * M + 10, (Or.inr (Or.inr (Or.inl (by rw [prod19 X Z K M 18 11 hK hM]; generalize 19 * K * M + K * 11 + 18 * M = Q; lib_int))))⟩
  · exact ⟨19 * K * M + K * 16 + 18 * M + 15, (Or.inr (Or.inl (by rw [prod19 X Z K M 18 16 hK hM]; generalize 19 * K * M + K * 16 + 18 * M = Q; lib_int)))⟩
  · exact ⟨19 * K * M + K * 17 + 18 * M + 16, (Or.inl (by rw [prod19 X Z K M 18 17 hK hM]; generalize 19 * K * M + K * 17 + 18 * M = Q; lib_int))⟩

theorem step19 (X Y K L : Int) (hK : X = 19 * K + 2 ∨ X = 19 * K + 3 ∨ X = 19 * K + 8 ∨ X = 19 * K + 10 ∨ X = 19 * K + 12 ∨ X = 19 * K + 13 ∨ X = 19 * K + 14 ∨ X = 19 * K + 15 ∨ X = 19 * K + 18) (hL : Y = 19 * L + 2 ∨ Y = 19 * L + 3 ∨ Y = 19 * L + 8 ∨ Y = 19 * L + 10 ∨ Y = 19 * L + 12 ∨ Y = 19 * L + 13 ∨ Y = 19 * L + 14 ∨ Y = 19 * L + 15 ∨ Y = 19 * L + 18) :
    ∃ W : Int, X * Y * Y = 19 * W + 2 ∨ X * Y * Y = 19 * W + 3 ∨ X * Y * Y = 19 * W + 8 ∨ X * Y * Y = 19 * W + 10 ∨ X * Y * Y = 19 * W + 12 ∨ X * Y * Y = 19 * W + 13 ∨ X * Y * Y = 19 * W + 14 ∨ X * Y * Y = 19 * W + 15 ∨ X * Y * Y = 19 * W + 18 := by
  obtain ⟨M, hM⟩ := sq19 Y L hL
  have e : X * Y * Y = X * (Y * Y) := by lib_int
  rw [e]
  rcases hK with hK | hK | hK | hK | hK | hK | hK | hK | hK
  · exact step19_0 _ K M _ hK hM
  · exact step19_1 _ K M _ hK hM
  · exact step19_2 _ K M _ hK hM
  · exact step19_3 _ K M _ hK hM
  · exact step19_4 _ K M _ hK hM
  · exact step19_5 _ K M _ hK hM
  · exact step19_6 _ K M _ hK hM
  · exact step19_7 _ K M _ hK hM
  · exact step19_8 _ K M _ hK hM

theorem pow_odd (hc : ∃ K, Int.ofNat (P + 1 + 1) = 19 * K + 2 ∨ Int.ofNat (P + 1 + 1) = 19 * K + 3 ∨ Int.ofNat (P + 1 + 1) = 19 * K + 8 ∨ Int.ofNat (P + 1 + 1) = 19 * K + 10 ∨ Int.ofNat (P + 1 + 1) = 19 * K + 12 ∨ Int.ofNat (P + 1 + 1) = 19 * K + 13 ∨ Int.ofNat (P + 1 + 1) = 19 * K + 14 ∨ Int.ofNat (P + 1 + 1) = 19 * K + 15 ∨ Int.ofNat (P + 1 + 1) = 19 * K + 18) (k : Nat) : ∃ K : Int, Int.ofNat ((P + 1 + 1) ^ (2 * k + 1)) = 19 * K + 2 ∨ Int.ofNat ((P + 1 + 1) ^ (2 * k + 1)) = 19 * K + 3 ∨ Int.ofNat ((P + 1 + 1) ^ (2 * k + 1)) = 19 * K + 8 ∨ Int.ofNat ((P + 1 + 1) ^ (2 * k + 1)) = 19 * K + 10 ∨ Int.ofNat ((P + 1 + 1) ^ (2 * k + 1)) = 19 * K + 12 ∨ Int.ofNat ((P + 1 + 1) ^ (2 * k + 1)) = 19 * K + 13 ∨ Int.ofNat ((P + 1 + 1) ^ (2 * k + 1)) = 19 * K + 14 ∨ Int.ofNat ((P + 1 + 1) ^ (2 * k + 1)) = 19 * K + 15 ∨ Int.ofNat ((P + 1 + 1) ^ (2 * k + 1)) = 19 * K + 18 := by
  obtain ⟨L, hL⟩ := hc
  induction k with
  | zero => exact ⟨L, by rw [show (P + 1 + 1) ^ (2 * 0 + 1) = P + 1 + 1 from Nat.one_mul _]; exact hL⟩
  | succ k ih =>
    obtain ⟨K, hK⟩ := ih
    have e : Int.ofNat ((P + 1 + 1) ^ (2 * (k + 1) + 1)) = Int.ofNat ((P + 1 + 1) ^ (2 * k + 1)) * Int.ofNat (P + 1 + 1) * Int.ofNat (P + 1 + 1) := by
      rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by lib_nat]; rfl
    rw [e]
    exact step19 _ _ K L hK hL

/-- **c_W(p^(2k+1)) = 0** at an inert prime. -/
theorem cw19_odd (W : Int × Int → Int × Int) (hc : ∃ K, Int.ofNat (P + 1 + 1) = 19 * K + 2 ∨ Int.ofNat (P + 1 + 1) = 19 * K + 3 ∨ Int.ofNat (P + 1 + 1) = 19 * K + 8 ∨ Int.ofNat (P + 1 + 1) = 19 * K + 10 ∨ Int.ofNat (P + 1 + 1) = 19 * K + 12 ∨ Int.ofNat (P + 1 + 1) = 19 * K + 13 ∨ Int.ofNat (P + 1 + 1) = 19 * K + 14 ∨ Int.ofNat (P + 1 + 1) = 19 * K + 15 ∨ Int.ofNat (P + 1 + 1) = 19 * K + 18) (k : Nat) : cw19 W ((P + 1 + 1) ^ (2 * k + 1)) = (Ring19.ring19 LibInt.intR).zero := by
  obtain ⟨K, hK⟩ := pow_odd P hc k
  exact cw19_zero W _ K hK

end Inert19

#print axioms Inert19.nsq_0
#print axioms Inert19.nsq_1
#print axioms Inert19.nsq_2
#print axioms Inert19.nsq_3
#print axioms Inert19.nsq_4
#print axioms Inert19.nsq_5
#print axioms Inert19.nsq_6
#print axioms Inert19.nsq_7
#print axioms Inert19.nsq_8
#print axioms Inert19.nsq_9
#print axioms Inert19.en_mod19
#print axioms Inert19.cw19_zero
#print axioms Inert19.en_Pi
#print axioms Inert19.nrm_Pi
#print axioms Inert19.cj_Pi
#print axioms Inert19.not_p
#print axioms Inert19.dvd_conv
#print axioms Inert19.split_sq
#print axioms Inert19.inert_div
#print axioms Inert19.nat_pow2
#print axioms Inert19.factor_inert
#print axioms Inert19.prim_nPi
#print axioms Inert19.pw_neg
#print axioms Inert19.nrm_neg_one_pw
#print axioms Inert19.prim_inert
#print axioms Inert19.nrm_nPi
#print axioms Inert19.nrm_nPi_pw
#print axioms Inert19.cw19_even
#print axioms Inert19.prodD
#print axioms Inert19.prod19
#print axioms Inert19.sq19
#print axioms Inert19.step19_0
#print axioms Inert19.step19_1
#print axioms Inert19.step19_2
#print axioms Inert19.step19_3
#print axioms Inert19.step19_4
#print axioms Inert19.step19_5
#print axioms Inert19.step19_6
#print axioms Inert19.step19_7
#print axioms Inert19.step19_8
#print axioms Inert19.step19
#print axioms Inert19.pow_odd
#print axioms Inert19.cw19_odd
