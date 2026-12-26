/-
  lib/acc/AccZs4C.lean — T46 shared library, P vs NP cell 5' (round 1355, zs4_hard quadratic ladder Q2').
  compose2: AccZs4Q.compose with one exceptional block i0 whose size is 1 mod 4 (rest size 0 mod 4); the composed
  0/1 zero-sum point then has size 2 or 3 mod 4 (its second count bit is still 1). With i0 >= m it is compose.
  This removes the re-indexing step of round 1352: at most one block of size 1 mod 4 is kept as the exception.
    mid, dlt_self, dlt_ne, size_mix, compose2
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccZs4Q
namespace LibAccZs4C
set_option autoImplicit false
open LibMod (md md_add md_add_l md_add_r md_add_mul md_mul_r md_mul_l)
open LibAccCoverB (sumN sum_add sum_le sum_swap)
open LibAccTernPar (sum_congr)
open LibAccZs4Q (dlt beq_ne beq_self sum_dlt0 sum_dlt sum_mulr sum_md mul_le1 five three)

theorem sum_mulL (c : Nat) (f : Nat → Nat) (n : Nat) : c * sumN f n = sumN (fun j => c * f j) n := by
  rw [Nat.mul_comm, sum_mulr]
  exact sum_congr _ _ n (fun j _ => Nat.mul_comm _ _)

theorem mid (q : Nat) (hq : 0 < q) (a b c : Nat) : md q (a + b + c) = md q (a + md q b + c) := by
  rw [← md_add_l hq (a + b), ← md_add_r hq a b, md_add_l hq]

theorem dlt_self (i : Nat) : dlt i i = 1 := by
  show cond (Nat.beq i i) 1 0 = 1
  rw [beq_self]; rfl

theorem dlt_ne (i k : Nat) (h : i ≠ k) : dlt i k = 0 := by
  show cond (Nat.beq i k) 1 0 = 0
  rw [beq_ne i k h]; rfl

/-- the size of the composed point, with the exceptional block i0. -/
theorem size_mix (m i0 : Nat) (P M Rs : Nat → Nat)
    (hs : ∀ i, i < m → i ≠ i0 → md 4 (Rs i + 1) = 0) (hs0 : i0 < m → md 4 (Rs i0) = 0)
    (hQ : md 4 (sumN (fun i => P i + 3 * M i) m) = 2) (hM : ∀ i, M i ≤ 1) :
    md 4 (sumN (fun i => P i + M i * Rs i) m) = 2 ∨ md 4 (sumN (fun i => P i + M i * Rs i) m) = 3 := by
  have hc : md 4 (sumN (fun i => P i + M i * Rs i + 3 * (M i * dlt i i0)) m) = 2 := by
    rw [sum_md 4 (by decide) _ (fun i => P i + 3 * M i) m (fun i hi => ?_)]
    · exact hQ
    · match Nat.decEq i i0 with
      | isTrue q =>
        have hz : md 4 (Rs i) = 0 := by rw [q]; exact hs0 (q ▸ hi)
        rw [q, dlt_self, ← q, mid 4 (by decide), ← md_mul_r (by decide) (M i), hz, ← mid 4 (by decide)]
        exact congrArg (md 4) (by lib_nat)
      | isFalse q =>
        rw [dlt_ne i i0 q, mid 4 (by decide), ← md_mul_r (by decide) (M i), three _ (hs i hi q), ← mid 4 (by decide)]
        exact congrArg (md 4) (by lib_nat)
  have sp : sumN (fun i => P i + M i * Rs i + 3 * (M i * dlt i i0)) m =
      sumN (fun i => P i + M i * Rs i) m + 3 * sumN (fun i => dlt i i0 * M i) m := by
    rw [sum_add, sum_mulL]
    refine congrArg _ (sum_congr _ _ m (fun i _ => by lib_nat))
  rw [sp] at hc
  match Nat.lt_or_ge i0 m with
  | .inl l =>
    rw [sum_dlt i0 M m l] at hc
    -- S + 3 M i0 = 2 mod 4 with M i0 in {0, 1}
    generalize sumN (fun i => P i + M i * Rs i) m = S at hc ⊢
    cases e : M i0 with
    | zero => rw [e] at hc; left; rw [Nat.mul_zero, Nat.add_zero] at hc; exact hc
    | succ k =>
      have k0 : k = 0 := Nat.le_antisymm (Nat.le_of_succ_le_succ (show k + 1 ≤ 1 by rw [← e]; exact hM i0)) (Nat.zero_le k)
      rw [e, k0] at hc
      right
      have h4 : md 4 (S + 3 * (0 + 1) + 1) = md 4 (2 + 1) := by rw [← md_add_l (by decide), hc]
      have h5 : md 4 (S + 4 * 1) = md 4 S := md_add_mul (by decide) S 1
      rw [show S + 3 * (0 + 1) + 1 = S + 4 * 1 by lib_nat, h5] at h4
      exact h4
  | .inr g =>
    rw [sum_dlt0 i0 M m g, Nat.mul_zero, Nat.add_zero] at hc
    exact .inl hc

/-- **Composition with one exceptional block.** -/
theorem compose2 (n m B i0 : Nat) (g : Nat → Nat → Nat) (e : Nat → Nat) (R : Nat → Nat → Nat) (P M : Nat → Nat)
    (hPM : ∀ i, P i + M i ≤ 1)
    (hdis : ∀ j, j < n → sumN (fun i => dlt j (e i) + R i j) m ≤ 1)
    (he : ∀ i, i < m → e i < n)
    (hz : ∀ i, i < m → ∀ t, t < B → md 6 (sumN (fun j => R i j * g j t) n + g (e i) t) = 0)
    (hs : ∀ i, i < m → i ≠ i0 → md 4 (sumN (fun j => R i j) n + 1) = 0)
    (hs0 : i0 < m → md 4 (sumN (fun j => R i0 j) n) = 0)
    (hP : ∀ t, t < B → md 6 (sumN (fun i => (P i + 5 * M i) * g (e i) t) m) = 0)
    (hQ : md 4 (sumN (fun i => P i + 3 * M i) m) = 2) :
    (∀ j, j < n → sumN (fun i => P i * dlt j (e i) + M i * R i j) m ≤ 1) ∧
    (∀ t, t < B → md 6 (sumN (fun j => sumN (fun i => P i * dlt j (e i) + M i * R i j) m * g j t) n) = 0) ∧
    (md 4 (sumN (fun j => sumN (fun i => P i * dlt j (e i) + M i * R i j) m) n) = 2 ∨
     md 4 (sumN (fun j => sumN (fun i => P i * dlt j (e i) + M i * R i j) m) n) = 3) := by
  have hP1 : ∀ i, P i ≤ 1 := fun i => Nat.le_trans (Nat.le_add_right _ _) (hPM i)
  have hM1 : ∀ i, M i ≤ 1 := fun i => Nat.le_trans (Nat.le_add_left _ _) (hPM i)
  refine ⟨fun j hj => ?_, fun t ht => ?_, ?_⟩
  · refine Nat.le_trans (sum_le _ _ m (fun i _ => ?_)) (hdis j hj)
    exact Nat.add_le_add (mul_le1 _ _ (hP1 i)) (mul_le1 _ _ (hM1 i))
  · have e1 : sumN (fun j => sumN (fun i => P i * dlt j (e i) + M i * R i j) m * g j t) n =
        sumN (fun i => P i * g (e i) t + M i * sumN (fun j => R i j * g j t) n) m := by
      rw [sum_congr _ (fun j => sumN (fun i => (P i * dlt j (e i) + M i * R i j) * g j t) m) n
        (fun j _ => sum_mulr _ _ m), sum_swap]
      refine sum_congr _ _ m (fun i hi => ?_)
      rw [sum_congr _ (fun j => P i * (dlt j (e i) * g j t) + M i * (R i j * g j t)) n (fun j _ => by lib_nat),
        sum_add, ← sum_mulL (P i), ← sum_mulL (M i), sum_dlt (e i) (fun j => g j t) n (he i hi)]
    rw [e1, sum_md 6 (by decide) _ (fun i => (P i + 5 * M i) * g (e i) t) m (fun i hi => ?_)]
    · exact hP t ht
    · rw [← md_add_r (by decide) (P i * g (e i) t), ← md_mul_r (by decide) (M i), five _ _ (hz i hi t ht),
        md_mul_r (by decide), md_add_r (by decide)]
      exact congrArg (md 6) (by lib_nat)
  · have e1 : sumN (fun j => sumN (fun i => P i * dlt j (e i) + M i * R i j) m) n =
        sumN (fun i => P i + M i * sumN (fun j => R i j) n) m := by
      rw [sum_swap]
      refine sum_congr _ _ m (fun i hi => ?_)
      rw [sum_congr _ (fun j => P i * (dlt j (e i) * 1) + M i * R i j) n (fun j _ => by lib_nat),
        sum_add, ← sum_mulL (P i), ← sum_mulL (M i), sum_dlt (e i) (fun _ => 1) n (he i hi), Nat.mul_one]
    rw [e1]
    exact size_mix m i0 P M (fun i => sumN (fun j => R i j) n) hs hs0 hQ hM1

end LibAccZs4C

#print axioms LibAccZs4C.sum_mulL
#print axioms LibAccZs4C.mid
#print axioms LibAccZs4C.dlt_self
#print axioms LibAccZs4C.dlt_ne
#print axioms LibAccZs4C.size_mix
#print axioms LibAccZs4C.compose2
