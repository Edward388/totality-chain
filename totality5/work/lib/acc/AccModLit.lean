/-
  lib/acc/AccModLit.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 142: exactly when one MOD gate
  over literals computes AND. A MOD_{m+1} gate accepting at 0 over the n negated literals (the count cnt0 of false
  variables) computes AND_n if and only if n < m+1 (mod_and_iff). The forward direction uses the input with the
  first m+1 variables false (count m+1, divisible, but AND false). So AccMod6Cheap (n ≤ 5 for m+1 = 6) is sharp,
  the prime 3 gets n ≤ 2, and in general one acceptance gate covers fewer variables than its modulus: the switch
  count of its symmetric output (wall W25) is the modulus.
    mone, dvs, ble_false, ble_true, xm, cnt_xm_lo, cnt_xm, and_x0, mod_and_iff
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMod6Cheap

namespace LibAccModLit
open LibAccModOr LibAccModOrQ LibAccMod6Cheap

theorem mone (a : Int) : a = a * 1 := by lib_int

theorem dvs (m c : Nat) (hc : c < m + 1) : Dv (Int.ofNat (m + 1)) (Int.ofNat c) ↔ c = 0 :=
  ⟨fun ⟨t, ht⟩ => match t, ht with
    | .ofNat 0, h => Int.ofNat.inj h
    | .ofNat (k + 1), h =>
      have e : c = (m + 1) * k + (m + 1) := Int.ofNat.inj h
      absurd (Nat.le_trans (Nat.le_trans (Nat.le_add_left (m + 1) ((m + 1) * k)) (Nat.le_of_eq e.symm)) (Nat.le_of_lt_succ hc))
        (Nat.not_succ_le_self m)
    | .negSucc _, h => Int.noConfusion h,
   fun h => ⟨0, by rw [h]; rfl⟩⟩

theorem ble_false : ∀ j i, i < j → Nat.ble j i = false
  | 0, i, h => absurd h (Nat.not_lt_zero i)
  | _ + 1, 0, _ => rfl
  | j + 1, i + 1, h => ble_false j i (Nat.lt_of_succ_lt_succ h)

theorem ble_true : ∀ j i, j ≤ i → Nat.ble j i = true
  | 0, _, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | j + 1, i + 1, h => ble_true j i (Nat.le_of_succ_le_succ h)

/-- the input with the variables i < j false. -/
def xm (j : Nat) : Nat → Bool := fun i => Nat.ble j i

theorem cnt_xm_lo (j : Nat) : ∀ k, k ≤ j → cnt0 (xm j) k = k
  | 0, _ => rfl
  | k + 1, h => by
    show (match Nat.ble j k with | true => 0 | false => 1) + cnt0 (xm j) k = k + 1
    rw [ble_false j k h, cnt_xm_lo j k (Nat.le_of_succ_le h)]
    exact Nat.add_comm 1 k

theorem cnt_xm (j : Nat) : ∀ r, cnt0 (xm j) (j + r) = j
  | 0 => cnt_xm_lo j j (Nat.le_refl j)
  | r + 1 => by
    show (match Nat.ble j (j + r) with | true => 0 | false => 1) + cnt0 (xm j) (j + r) = j
    rw [ble_true j (j + r) (Nat.le_add_right j r), cnt_xm j r]
    exact Nat.zero_add j

theorem and_x0 (j : Nat) : ∀ n, 0 < j → 0 < n → andN (xm j) n = false
  | 0, _, h => absurd h (Nat.lt_irrefl 0)
  | 0 + 1, hj, _ => by
    show (Nat.ble j 0 && true) = false
    rw [ble_false j 0 hj]
    rfl
  | n + 1 + 1, hj, _ => by
    show (xm j (n + 1) && andN (xm j) (n + 1)) = false
    rw [and_x0 j (n + 1) hj (Nat.succ_pos n)]
    cases xm j (n + 1) <;> rfl

/-- **One MOD_{m+1} gate over literals computes AND_n exactly when n ≤ m.** -/
theorem mod_and_iff (m n : Nat) :
    (∀ x, Dv (Int.ofNat (m + 1)) (Int.ofNat (cnt0 x n)) ↔ andN x n = true) ↔ n < m + 1 :=
  ⟨fun H => match Nat.lt_or_ge n (m + 1) with
    | Or.inl h => h
    | Or.inr h => match Nat.le.dest h with
      | ⟨r, hr⟩ => by
        have hc : cnt0 (xm (m + 1)) n = m + 1 := by
          rw [← hr]
          exact cnt_xm (m + 1) r
        have hd : Dv (Int.ofNat (m + 1)) (Int.ofNat (cnt0 (xm (m + 1)) n)) := ⟨1, by rw [hc]; exact mone _⟩
        have ha := (H (xm (m + 1))).mp hd
        rw [and_x0 (m + 1) n (Nat.succ_pos m) (Nat.lt_of_lt_of_le (Nat.succ_pos m) h)] at ha
        exact Bool.noConfusion ha,
   fun h x => (dvs m _ (Nat.lt_of_le_of_lt (cnt_le x n) h)).trans (cnt_zero x n)⟩

end LibAccModLit

#print axioms LibAccModLit.mone
#print axioms LibAccModLit.dvs
#print axioms LibAccModLit.ble_false
#print axioms LibAccModLit.ble_true
#print axioms LibAccModLit.cnt_xm_lo
#print axioms LibAccModLit.cnt_xm
#print axioms LibAccModLit.and_x0
#print axioms LibAccModLit.mod_and_iff
