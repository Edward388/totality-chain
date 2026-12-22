import lib.acc.AccYFold
/-
  lib/acc/AccYSupp.lean — T46 shared library, P vs NP cell 5' (round 443, Smolensky lemma part 7: ±1 support degree).
  YS n k f: f is mod 3 a combination of ±1 monomials y_S on the first n positions with |S| ≤ k (coefficients of larger
  S vanish mod 3). Closed under raising k (ys_mono), sums (ys_add), scalar multiples (ys_smul); constants have
  support degree 0 (ys_const). Helpers: allsum_zero, allsum_md0, ble_false_of, sz_upd.
    allsum_zero, allsum_md0, ble_false_of, sz_upd, ys_mono, ys_add, ys_smul, const_sum, ys_const
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccYSupp
open LibMod
open LibAccDeg3 (upd)
open LibAccOrApprox (allsum allsum_congr allsum_add upd_at)
open LibAccOrAmp (allsum_mulc)
open LibAccYExp (yv ymon)
open LibAccYMul (ymon_congr)
open LibAccYFold (sz allsum_mdc ble_false)

def YS (n k : Nat) (f : (Nat → Bool) → Nat) : Prop :=
  ∃ c : (Nat → Bool) → Nat, (∀ s, Nat.ble (sz s n) k = false → md 3 (c s) = 0) ∧
    ∀ x, md 3 (f x) = md 3 (allsum n (fun s => c s * ymon s x n))

theorem allsum_zero : ∀ n, allsum n (fun _ => 0) = 0
  | 0 => rfl
  | n + 1 => by
    show allsum n (fun _ => 0) + allsum n (fun _ => 0) = 0
    rw [allsum_zero n]

theorem allsum_md0 (n : Nat) (F : (Nat → Bool) → Nat) (h : ∀ s, md 3 (F s) = 0) : md 3 (allsum n F) = 0 := by
  rw [allsum_mdc n F (fun _ => 0) (fun s => h s), allsum_zero]
  rfl

theorem ble_false_of (a h : Nat) (hl : h + 1 ≤ a) : Nat.ble a h = false := by
  cases e : Nat.ble a h with
  | false => rfl
  | true => exact absurd (Nat.le_trans hl (Nat.le_of_ble_eq_true e)) (Nat.not_succ_le_self h)

theorem sz_upd (s : Nat → Bool) (j : Nat) (b : Bool) : ∀ n, n ≤ j → sz (upd s j b) n = sz s n
  | 0, _ => rfl
  | n + 1, h => by
    show sz (upd s j b) n + cond (cond (Nat.beq n j) b (s n)) 1 0 = sz s n + cond (s n) 1 0
    rw [sz_upd s j b n (Nat.le_of_succ_le h), LibAccMod2Affine.beq_ne (Nat.ne_of_lt h)]
    rfl

theorem ys_mono (n k k' : Nat) (f : (Nat → Bool) → Nat) (hk : k ≤ k') : YS n k f → YS n k' f
  | ⟨c, hc, he⟩ => ⟨c, fun s hs => hc s (ble_false_of _ _ (Nat.le_trans (Nat.succ_le_succ hk) (ble_false _ _ hs))), he⟩

theorem ys_add (n k : Nat) (f g : (Nat → Bool) → Nat) : YS n k f → YS n k g → YS n k (fun x => f x + g x)
  | ⟨c, hc, he⟩, ⟨d, hd, hg⟩ => ⟨fun s => c s + d s, fun s hs => by
      show md 3 (c s + d s) = 0
      rw [md_add (by decide : 0 < 3), hc s hs, hd s hs]
      rfl, fun x => by
      show md 3 (f x + g x) = md 3 (allsum n (fun s => (c s + d s) * ymon s x n))
      rw [allsum_congr n _ (fun s => c s * ymon s x n + d s * ymon s x n) (fun s => by
            generalize c s = a
            generalize d s = b
            generalize ymon s x n = y
            lib_nat),
        allsum_add, md_add (by decide : 0 < 3), he x, hg x, ← md_add (by decide : 0 < 3)]⟩

theorem ys_smul (n k a : Nat) (f : (Nat → Bool) → Nat) : YS n k f → YS n k (fun x => a * f x)
  | ⟨c, hc, he⟩ => ⟨fun s => a * c s, fun s hs => by
      show md 3 (a * c s) = 0
      rw [md_mul (by decide : 0 < 3), hc s hs, Nat.mul_zero]
      rfl, fun x => by
      show md 3 (a * f x) = md 3 (allsum n (fun s => a * c s * ymon s x n))
      rw [allsum_congr n _ (fun s => c s * ymon s x n * a) (fun s => by
            generalize c s = b
            generalize ymon s x n = y
            lib_nat),
        allsum_mulc, md_mul (by decide : 0 < 3), he x, ← md_mul (by decide : 0 < 3), Nat.mul_comm]⟩

theorem const_sum (x : Nat → Bool) (a : Nat) : ∀ n,
    allsum n (fun s => cond (Nat.beq (sz s n) 0) a 0 * ymon s x n) = a
  | 0 => by
    show cond (Nat.beq 0 0) a 0 * 1 = a
    exact Nat.mul_one a
  | n + 1 => by
    show allsum n (fun s => cond (Nat.beq (sz (upd s n false) (n + 1)) 0) a 0 * ymon (upd s n false) x (n + 1))
      + allsum n (fun s => cond (Nat.beq (sz (upd s n true) (n + 1)) 0) a 0 * ymon (upd s n true) x (n + 1)) = a
    have e0 : ∀ s, cond (Nat.beq (sz (upd s n false) (n + 1)) 0) a 0 * ymon (upd s n false) x (n + 1)
        = cond (Nat.beq (sz s n) 0) a 0 * ymon s x n := fun s => by
      show cond (Nat.beq (sz (upd s n false) n + cond (upd s n false n) 1 0) 0) a 0
          * (ymon (upd s n false) x n * cond (upd s n false n) (yv (x n)) 1) = _
      rw [upd_at, sz_upd s n false n (Nat.le_refl n), LibAccYExp.ymon_upd s x n false n (Nat.le_refl n)]
      show cond (Nat.beq (sz s n + 0) 0) a 0 * (ymon s x n * 1) = _
      rw [Nat.add_zero, Nat.mul_one]
    have e1 : ∀ s, cond (Nat.beq (sz (upd s n true) (n + 1)) 0) a 0 * ymon (upd s n true) x (n + 1) = 0 := fun s => by
      show cond (Nat.beq (sz (upd s n true) n + cond (upd s n true n) 1 0) 0) a 0 * _ = 0
      rw [upd_at]
      show cond (Nat.beq (sz (upd s n true) n + 1) 0) a 0 * _ = 0
      exact Nat.zero_mul _
    rw [allsum_congr n _ _ e0, allsum_congr n _ _ e1, const_sum x a n, allsum_zero, Nat.add_zero]

/-- **Constants have ±1 support degree 0.** -/
theorem ys_const (n a : Nat) : YS n 0 (fun _ => a) :=
  ⟨fun s => cond (Nat.beq (sz s n) 0) a 0, fun s hs => by
    have h1 := ble_false _ _ hs
    show md 3 (cond (Nat.beq (sz s n) 0) a 0) = 0
    rw [LibAccMod2Affine.beq_ne (Nat.ne_of_gt h1)]
    rfl, fun x => by
    show md 3 a = md 3 (allsum n (fun s => cond (Nat.beq (sz s n) 0) a 0 * ymon s x n))
    rw [const_sum x a n]⟩

end LibAccYSupp

#print axioms LibAccYSupp.allsum_zero
#print axioms LibAccYSupp.allsum_md0
#print axioms LibAccYSupp.ble_false_of
#print axioms LibAccYSupp.sz_upd
#print axioms LibAccYSupp.ys_mono
#print axioms LibAccYSupp.ys_add
#print axioms LibAccYSupp.ys_smul
#print axioms LibAccYSupp.const_sum
#print axioms LibAccYSupp.ys_const
