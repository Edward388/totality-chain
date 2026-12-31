/-
  lib/acc/AccAmpDepth.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, step B1 (C3)): an explicit choice of the
  amplification depth j in the folding step. The step needs 2 norm r < m^(2^j); here j = depth (2 norm r), the least j
  with 2 norm r < 2^j, found by a search with fuel (no well-founded recursion).
    depth_spec    B < 2^(depth B)
    depth_le      2^(depth B) ≤ 2B + 1          (so j is about log2 B: the price of amplification stays polynomial)
    depth_three   3^(depth B) ≤ (2B + 1)^2      (the degree factor 3^j of the amplifier)
    pow2_le_sqNat 2 ≤ m → 2^j ≤ m^(2^j)
    fold_depth    2 ≤ m → 2N < m^(2^(depth (2N)))
    fold_auto     the folding step (fold_step) with j = depth (2 norm r): no side condition left
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFoldStep

namespace LibAccAmpDepth
open LibInt LibAccMultilin LibAccPolyAmp LibAccModAmp LibAccBMod LibAccEvalI LibAccSubstM LibAccFoldStep

/-- search: the first j' ≥ j (at most f more steps) with B < 2^j'. -/
def depthAux (B : Nat) : Nat → Nat → Nat
  | 0, j => j
  | f + 1, j =>
    match Nat.ble (B + 1) (2 ^ j) with
    | true => j
    | false => depthAux B f (j + 1)

/-- the amplification depth for a bound B. -/
def depth (B : Nat) : Nat := depthAux B B 0

theorem lt_pow2 : ∀ k : Nat, k < 2 ^ k
  | 0 => Nat.zero_lt_one
  | k + 1 => by
    have h : k + 1 ≤ 2 ^ k := lt_pow2 k
    have h1 : 1 ≤ 2 ^ k := Nat.le_trans (Nat.le_add_left 1 k) h
    show k + 1 + 1 ≤ 2 ^ k * 2
    have e : 2 ^ k * 2 = 2 ^ k + 2 ^ k := by generalize 2 ^ k = P; lib_nat
    rw [e]
    exact Nat.add_le_add h h1

theorem depthAux_spec (B : Nat) : ∀ f j, B < 2 ^ (j + f) → B < 2 ^ depthAux B f j
  | 0, _, h => h
  | f + 1, j, h => by
    show B < 2 ^ (match Nat.ble (B + 1) (2 ^ j) with | true => j | false => depthAux B f (j + 1))
    cases hb : Nat.ble (B + 1) (2 ^ j)
    · show B < 2 ^ depthAux B f (j + 1)
      have e : j + 1 + f = j + (f + 1) := by lib_nat
      exact depthAux_spec B f (j + 1) (by rw [e]; exact h)
    · exact le_of_ble _ _ hb

theorem depthAux_le (B : Nat) : ∀ f j, 2 ^ j ≤ 2 * B + 1 → 2 ^ depthAux B f j ≤ 2 * B + 1
  | 0, _, h => h
  | f + 1, j, h => by
    show 2 ^ (match Nat.ble (B + 1) (2 ^ j) with | true => j | false => depthAux B f (j + 1)) ≤ 2 * B + 1
    cases hb : Nat.ble (B + 1) (2 ^ j)
    · show 2 ^ depthAux B f (j + 1) ≤ 2 * B + 1
      have h' : 2 ^ j ≤ B := Nat.le_of_lt_succ (lt_of_ble_false _ _ hb)
      apply depthAux_le B f (j + 1)
      show 2 ^ j * 2 ≤ 2 * B + 1
      exact Nat.le_trans (Nat.mul_le_mul_right 2 h') (Nat.le.intro (show B * 2 + 1 = 2 * B + 1 by lib_nat))
    · exact h

theorem depth_spec (B : Nat) : B < 2 ^ depth B :=
  depthAux_spec B B 0 (by rw [show 0 + B = B by lib_nat]; exact lt_pow2 B)

theorem depth_le (B : Nat) : 2 ^ depth B ≤ 2 * B + 1 :=
  depthAux_le B B 0 (Nat.le_add_left 1 (2 * B))

theorem pow3_le : ∀ j : Nat, 3 ^ j ≤ 2 ^ j * 2 ^ j
  | 0 => Nat.le_refl 1
  | j + 1 => by
    show 3 ^ j * 3 ≤ 2 ^ j * 2 * (2 ^ j * 2)
    have e : 2 ^ j * 2 * (2 ^ j * 2) = 2 ^ j * 2 ^ j * 4 := by generalize 2 ^ j = P; lib_nat
    rw [e]
    exact Nat.mul_le_mul (pow3_le j) (Nat.le_succ 3)

theorem depth_three (B : Nat) : 3 ^ depth B ≤ (2 * B + 1) * (2 * B + 1) :=
  Nat.le_trans (pow3_le _) (Nat.mul_le_mul (depth_le B) (depth_le B))

theorem two_le_sqNat {m : Nat} (hm : 2 ≤ m) : ∀ j, 2 ≤ sqNat m j
  | 0 => hm
  | j + 1 => by
    show 2 ≤ sqNat m j * sqNat m j
    exact Nat.le_trans (Nat.le_add_right 2 2) (Nat.mul_le_mul (two_le_sqNat hm j) (two_le_sqNat hm j))

theorem pow2_le_sqNat {m : Nat} (hm : 2 ≤ m) : ∀ j, 2 ^ j ≤ sqNat m j
  | 0 => Nat.le_trans (Nat.le_add_left 1 1) hm
  | j + 1 => by
    show 2 ^ j * 2 ≤ sqNat m j * sqNat m j
    exact Nat.mul_le_mul (pow2_le_sqNat hm j) (two_le_sqNat hm j)

/-- **The depth is enough:** 2N < m^(2^j) for j = depth (2N). -/
theorem fold_depth {m : Nat} (hm : 2 ≤ m) (N : Nat) : 2 * N < sqNat m (depth (2 * N)) :=
  Nat.lt_of_lt_of_le (depth_spec (2 * N)) (pow2_le_sqNat hm _)

/-- **One folding step with the depth chosen from the norm.** -/
theorem fold_auto {m : Nat} (hm : 2 ≤ m) (n : Nat) (Q : Nat → PolM)
    (h01 : ∀ x i, bmod m (evalM n x (Q i)) = 0 ∨ bmod m (evalM n x (Q i)) = 1)
    (r : List (Int × List Nat)) (h : Int → Bool) (x : Nat) :
    h (evalI r (gateV n m Q x)) = h (bmod (sqNat m (depth (2 * norm r)))
      (evalM n x (substM n (fun i => ampMN n (depth (2 * norm r)) (Q i)) r))) :=
  fold_step (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hm) n _ Q h01 r (fold_depth hm (norm r)) h x

end LibAccAmpDepth

#print axioms LibAccAmpDepth.lt_pow2
#print axioms LibAccAmpDepth.depth_spec
#print axioms LibAccAmpDepth.depth_le
#print axioms LibAccAmpDepth.depth_three
#print axioms LibAccAmpDepth.pow2_le_sqNat
#print axioms LibAccAmpDepth.fold_depth
#print axioms LibAccAmpDepth.fold_auto

#print axioms LibAccAmpDepth.depthAux_spec
#print axioms LibAccAmpDepth.depthAux_le
#print axioms LibAccAmpDepth.pow3_le
#print axioms LibAccAmpDepth.two_le_sqNat
