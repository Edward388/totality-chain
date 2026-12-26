/-
  lib/acc/AccFloor.lean — T46 shared library, P vs NP cell 5' (round 757). **Floor division inequalities.** With
  dv d a the floor of a / d (LibMod): d x <= a gives x <= dv d a (le_dv); a < d (x + 1) gives dv d a <= x (dv_le_of_lt);
  floors add up to at most the floor of the sum (dv_add_le, gsum_dv) and at least the floor of the sum minus the number
  of terms (dv_sum_le); the floor decreases in the divisor and increases in the dividend (dv_mono_den, dv_mono_num);
  dv d (c d) <= c (dv_mul_self). Used to charge won pairs to partner gates without fractions.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccAsgAvg
namespace LibAccFloor
set_option autoImplicit false
open LibAccDep2Sep (gsum)
open LibAccWires32Sq (mul_le_cancel)

theorem dv_mul_le (d a : Nat) : d * LibMod.dv d a ≤ a := by
  have s := LibMod.spec d a
  exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq s.symm)

theorem le_dv (d a x : Nat) (hd : 0 < d) (h : d * x ≤ a) : x ≤ LibMod.dv d a := by
  cases Nat.lt_or_ge (LibMod.dv d a) x with
  | inr g => exact g
  | inl l =>
    exfalso
    have s := LibMod.spec d a
    have ml := LibMod.md_lt hd a
    have a1 : d * (LibMod.dv d a + 1) ≤ d * x := Nat.mul_le_mul_left d l
    have e : d * (LibMod.dv d a + 1) = d * LibMod.dv d a + d := by lib_nat
    rw [e] at a1
    have a2 : d * LibMod.dv d a + d ≤ d * LibMod.dv d a + LibMod.md d a := by rw [← s]; exact Nat.le_trans a1 h
    have a3 := LibAccPeel.add_le_cancel d (LibMod.md d a) (d * LibMod.dv d a)
      (by rw [Nat.add_comm d, Nat.add_comm (LibMod.md d a)]; exact a2)
    exact absurd (Nat.lt_of_lt_of_le ml a3) (Nat.lt_irrefl _)

theorem dv_le_of_lt (d a x : Nat) (h : a < d * (x + 1)) : LibMod.dv d a ≤ x := by
  cases Nat.lt_or_ge x (LibMod.dv d a) with
  | inr g => exact g
  | inl l =>
    exfalso
    have a1 : d * (x + 1) ≤ d * LibMod.dv d a := Nat.mul_le_mul_left d l
    exact absurd (Nat.lt_of_lt_of_le h (Nat.le_trans a1 (dv_mul_le d a))) (Nat.lt_irrefl _)

theorem dv_add_le (d a b : Nat) (hd : 0 < d) : LibMod.dv d a + LibMod.dv d b ≤ LibMod.dv d (a + b) := by
  apply le_dv d (a + b) _ hd
  have e : d * (LibMod.dv d a + LibMod.dv d b) = d * LibMod.dv d a + d * LibMod.dv d b := by lib_nat
  rw [e]; exact Nat.add_le_add (dv_mul_le d a) (dv_mul_le d b)

theorem gsum_dv (d : Nat) (hd : 0 < d) (f : Nat → Nat) : ∀ q,
    gsum (fun i => LibMod.dv d (f i)) q ≤ LibMod.dv d (gsum f q)
  | 0 => Nat.zero_le _
  | q + 1 => by
    show gsum (fun i => LibMod.dv d (f i)) q + LibMod.dv d (f q) ≤ LibMod.dv d (gsum f q + f q)
    exact Nat.le_trans (Nat.add_le_add_right (gsum_dv d hd f q) _) (dv_add_le d _ _ hd)

theorem dv_add_ge (d a b : Nat) (hd : 0 < d) : LibMod.dv d (a + b) ≤ LibMod.dv d a + LibMod.dv d b + 1 := by
  apply dv_le_of_lt
  have sa := LibMod.spec d a
  have sb := LibMod.spec d b
  have ma := LibMod.md_lt hd a
  have mb := LibMod.md_lt hd b
  generalize LibMod.dv d a = qa at sa
  generalize LibMod.dv d b = qb at sb
  generalize LibMod.md d a = ra at sa ma
  generalize LibMod.md d b = rb at sb mb
  rw [sa, sb]
  have e : d * (qa + qb + 1 + 1) = d * qa + d * qb + (d + d) := by lib_nat
  rw [e]
  have e2 : d * qa + ra + (d * qb + rb) = d * qa + d * qb + (ra + rb) := by lib_nat
  rw [e2]
  exact Nat.add_lt_add_left (Nat.add_lt_add ma mb) _

theorem dv_sum_le (d : Nat) (hd : 0 < d) (f : Nat → Nat) : ∀ q,
    LibMod.dv d (gsum f q) ≤ gsum (fun i => LibMod.dv d (f i)) q + q
  | 0 => by
    show LibMod.dv d 0 ≤ 0
    exact dv_le_of_lt d 0 0 (by rw [Nat.zero_add, Nat.mul_one]; exact hd)
  | q + 1 => by
    show LibMod.dv d (gsum f q + f q) ≤ gsum (fun i => LibMod.dv d (f i)) q + LibMod.dv d (f q) + (q + 1)
    refine Nat.le_trans (dv_add_ge d _ _ hd) ?_
    have ih := dv_sum_le d hd f q
    have e : gsum (fun i => LibMod.dv d (f i)) q + LibMod.dv d (f q) + (q + 1)
        = (gsum (fun i => LibMod.dv d (f i)) q + q) + LibMod.dv d (f q) + 1 := by
      generalize gsum (fun i => LibMod.dv d (f i)) q = A
      generalize LibMod.dv d (f q) = B
      lib_nat
    rw [e]
    exact Nat.add_le_add_right (Nat.add_le_add_right ih _) 1

theorem dv_mono_den (d d' a : Nat) (hd : 0 < d) (h : d ≤ d') : LibMod.dv d' a ≤ LibMod.dv d a :=
  le_dv d a _ hd (Nat.le_trans (Nat.mul_le_mul_right _ h) (dv_mul_le d' a))

theorem dv_mono_num (d a b : Nat) (hd : 0 < d) (h : a ≤ b) : LibMod.dv d a ≤ LibMod.dv d b :=
  le_dv d b _ hd (Nat.le_trans (dv_mul_le d a) h)

theorem dv_mul_self (d c : Nat) (hd : 0 < d) : LibMod.dv d (c * d) ≤ c := by
  obtain ⟨k, hk⟩ := Nat.le.dest hd
  have e : d = k + 1 := by rw [← hk, Nat.add_comm]
  apply mul_le_cancel k
  rw [← e]
  exact Nat.le_trans (dv_mul_le d (c * d)) (Nat.le_of_eq (Nat.mul_comm c d))

end LibAccFloor

#print axioms LibAccFloor.dv_mul_le
#print axioms LibAccFloor.le_dv
#print axioms LibAccFloor.dv_le_of_lt
#print axioms LibAccFloor.dv_add_le
#print axioms LibAccFloor.gsum_dv
#print axioms LibAccFloor.dv_add_ge
#print axioms LibAccFloor.dv_sum_le
#print axioms LibAccFloor.dv_mono_den
#print axioms LibAccFloor.dv_mono_num
#print axioms LibAccFloor.dv_mul_self
