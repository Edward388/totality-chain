/-
  lib/acc/AccTBFan.lean — T46 shared library, P vs NP cell 5' (round 1012, W66small).
  **Tardos-Barrington lower bound for MOD_6 with fan-in s.** Gates g i read only S i, with at most s inputs among the
  first n (cntS (S i) n <= s). If the number of gates that are on, mod 6, separates the origin from every input that is
  nonzero among the first n, then n < (s+1) (2^(s+1) (2s) + 1) (tb6_n); so s >= log_2 n - O(log log n). Bridges from
  fan-in to the block hypotheses of AccTB6.tb6: cntS_split, cntS_mono, blk_le (inputs per block), anyM_le and
  touch_le (blocks touched). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccTB6
namespace LibAccTBFan
set_option autoImplicit false
open LibMod (md)

open LibAccInterp (cntS)
open LibAccTB6 (cnt anyM touch tb6)

theorem cntS_split (S : Nat → Bool) (a : Nat) : ∀ b, cntS S (a + b) = cntS S a + cntS (fun l => S (a + l)) b
  | 0 => rfl
  | b + 1 => by
    show cntS S (a + b) + cond (S (a + b)) 1 0 = cntS S a + (cntS (fun l => S (a + l)) b + cond (S (a + b)) 1 0)
    rw [cntS_split S a b, Nat.add_assoc]

theorem cntS_mono (S : Nat → Bool) (a b : Nat) (h : a ≤ b) : cntS S a ≤ cntS S b := by
  obtain ⟨d, hd⟩ := Nat.le.dest h
  rw [← hd, cntS_split]; exact Nat.le_add_right _ _

theorem cntS_eqOn (S T : Nat → Bool) : ∀ n, (∀ j, j < n → S j = T j) → cntS S n = cntS T n
  | 0, _ => rfl
  | n + 1, h => by
    show cntS S n + cond (S n) 1 0 = cntS T n + cond (T n) 1 0
    rw [cntS_eqOn S T n (fun j hj => h j (Nat.lt_succ_of_lt hj)), h n (Nat.lt_succ_self n)]

theorem anyM_le (f : Nat → Bool) : ∀ m, cond (anyM f m) 1 0 ≤ cntS f m
  | 0 => Nat.le_refl 0
  | m + 1 => by
    show cond (anyM f m || f m) 1 0 ≤ cntS f m + cond (f m) 1 0
    cases e : f m
    · rw [Bool.or_false]; exact anyM_le f m
    · rw [Bool.or_true]; exact Nat.le_add_left _ _

/-- A gate touches at most as many blocks as it has inputs in them. -/
theorem touch_le (S : Nat → Bool) (m : Nat) : ∀ k, cntS (fun j => touch S m j) k ≤ cntS S (k * m)
  | 0 => by rw [Nat.zero_mul]; exact Nat.le_refl 0
  | k + 1 => by
    show cntS (fun j => touch S m j) k + cond (anyM (fun l => S (k * m + l)) m) 1 0 ≤ cntS S ((k + 1) * m)
    rw [Nat.succ_mul, cntS_split]
    exact Nat.add_le_add (touch_le S m k) (anyM_le _ m)

theorem blk_le (S : Nat → Bool) (m j N : Nat) (h : j * m + m ≤ N) : cntS (fun l => S (j * m + l)) m ≤ cntS S N := by
  have e := cntS_split S (j * m) m
  exact Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq e.symm)) (cntS_mono S _ _ h)

/-- **Tardos-Barrington for MOD_6 with fan-in s.** Gates g i read only S i, with at most s inputs among the first n.
    If the mod-6 count of gates that are on separates the origin from every input that is nonzero among the first n,
    then every m with (s+1) m <= n satisfies m <= 2^(s+1) (2s); so n < (s+1) (2^(s+1) (2s) + 1). -/
theorem tb6_fan (r n s : Nat) (g : Nat → (Nat → Bool) → Bool) (S : Nat → Nat → Bool)
    (hg : ∀ i x y, (∀ z, S i z = true → x z = y z) → g i x = g i y)
    (hfan : ∀ i, cntS (S i) n ≤ s)
    (hSep : ∀ x, (∃ z, z < n ∧ x z = true) →
      md 6 (cnt (fun i => g i x) r) ≠ md 6 (cnt (fun i => g i (fun _ => false)) r)) :
    ∀ m, (s + 1) * m ≤ n → m ≤ 2 ^ (s + 1) * (s + s) := fun m hm =>
  tb6 r m s g S hg
    (fun i j hj => Nat.le_trans (blk_le (S i) m j n (Nat.le_trans (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right m hj)
      (Nat.le_trans (Nat.le_of_eq (Nat.mul_comm _ _)) (Nat.le_trans (Nat.le_of_eq (Nat.mul_comm _ _).symm) hm)))) (hfan i))
    (fun i => Nat.le_trans (touch_le (S i) m (s + 1)) (Nat.le_trans (cntS_mono (S i) _ _ hm) (hfan i)))
    (fun x ⟨z, hz, hx⟩ => hSep x ⟨z, Nat.lt_of_lt_of_le hz hm, hx⟩)

/-- The same as a bound on n. -/
theorem tb6_n (r n s : Nat) (g : Nat → (Nat → Bool) → Bool) (S : Nat → Nat → Bool)
    (hg : ∀ i x y, (∀ z, S i z = true → x z = y z) → g i x = g i y)
    (hfan : ∀ i, cntS (S i) n ≤ s)
    (hSep : ∀ x, (∃ z, z < n ∧ x z = true) →
      md 6 (cnt (fun i => g i x) r) ≠ md 6 (cnt (fun i => g i (fun _ => false)) r)) :
    n < (s + 1) * (2 ^ (s + 1) * (s + s) + 1) := by
  match Nat.lt_or_ge n ((s + 1) * (2 ^ (s + 1) * (s + s) + 1)) with
  | .inl h => exact h
  | .inr h => exact absurd (tb6_fan r n s g S hg hfan hSep _ h) (Nat.not_succ_le_self _)

end LibAccTBFan

#print axioms LibAccTBFan.cntS_split
#print axioms LibAccTBFan.cntS_mono
#print axioms LibAccTBFan.cntS_eqOn
#print axioms LibAccTBFan.anyM_le
#print axioms LibAccTBFan.touch_le
#print axioms LibAccTBFan.blk_le
#print axioms LibAccTBFan.tb6_fan
#print axioms LibAccTBFan.tb6_n
