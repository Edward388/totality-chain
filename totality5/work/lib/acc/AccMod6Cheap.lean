/-
  lib/acc/AccMod6Cheap.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 139: the composite modulus
  on the acceptance side. cnt0 x n counts the variables i < n with x i = false (a sum of n negated literals, degree
  1). For n ≤ 5 it is divisible by 6 exactly when AND_n is true (mod6_and): a MOD_6 gate accepting at 0 over single
  literals computes AND_5, because 6 divides a count ≤ 5 only at 0 — divisibility by 2 and by 3 vanish together only
  at weight 0. Over the prime 3 the same side needs degree ≥ n/2 (AccMod3Accept.mod3_acc_deg), so at n = 5 the
  modulus 6 is strictly cheaper: the smallest instance of the Barrington–Beigel–Rudich effect (wall W33).
    cnt0, cnt_le, cnt_zero, dv6_small, mod6_and
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMod3Accept

namespace LibAccMod6Cheap
open LibAccModOr LibAccModOrQ

def cnt0 (x : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => (match x k with | true => 0 | false => 1) + cnt0 x k

theorem cnt_le (x : Nat → Bool) : ∀ n, cnt0 x n ≤ n
  | 0 => Nat.le_refl 0
  | n + 1 => by
    show (match x n with | true => 0 | false => 1) + cnt0 x n ≤ n + 1
    match x n with
    | true => exact Nat.le_trans (Nat.le_of_eq (Nat.zero_add _)) (Nat.le_succ_of_le (cnt_le x n))
    | false => exact Nat.le_trans (Nat.le_of_eq (Nat.add_comm _ _)) (Nat.succ_le_succ (cnt_le x n))

theorem cnt_zero (x : Nat → Bool) : ∀ n, cnt0 x n = 0 ↔ andN x n = true
  | 0 => ⟨fun _ => rfl, fun _ => rfl⟩
  | n + 1 => by
    show (match x n with | true => 0 | false => 1) + cnt0 x n = 0 ↔ (x n && andN x n) = true
    match x n with
    | true =>
      have e : 0 + cnt0 x n = cnt0 x n := Nat.zero_add _
      rw [e]
      exact cnt_zero x n
    | false =>
      have e : 1 + cnt0 x n = cnt0 x n + 1 := Nat.add_comm _ _
      rw [e]
      exact ⟨fun h => Nat.noConfusion h, fun h => Bool.noConfusion h⟩

theorem dv6_small (c : Nat) (hc : c ≤ 5) : Dv 6 (Int.ofNat c) ↔ c = 0 :=
  ⟨fun ⟨t, ht⟩ => match t, ht with
    | .ofNat 0, h => Int.ofNat.inj h
    | .ofNat (m + 1), h =>
      have e : c = 6 * m + 6 := Int.ofNat.inj h
      absurd (Nat.le_trans (Nat.le_trans (Nat.le_add_left 6 (6 * m)) (Nat.le_of_eq e.symm)) hc)
        (Nat.not_succ_le_self 5)
    | .negSucc _, h => Int.noConfusion h,
   fun h => ⟨0, by rw [h]; rfl⟩⟩

/-- **MOD_6 accepting at 0 over n ≤ 5 literals computes AND_n.** -/
theorem mod6_and (x : Nat → Bool) (n : Nat) (hn : n ≤ 5) : Dv 6 (Int.ofNat (cnt0 x n)) ↔ andN x n = true :=
  (dv6_small _ (Nat.le_trans (cnt_le x n) hn)).trans (cnt_zero x n)

end LibAccMod6Cheap

#print axioms LibAccMod6Cheap.cnt_le
#print axioms LibAccMod6Cheap.cnt_zero
#print axioms LibAccMod6Cheap.dv6_small
#print axioms LibAccMod6Cheap.mod6_and
