/-
  bsd/GaussDvdDec.lean — T39 goal BB-1q-4c-2 (toward the irreducible divisor of a Gaussian integer): divisibility in
  Z[i] by a nonzero d is decided. With n = N(d) > 0 and c = a conj(d): d | a exactly when n divides both coordinates of
  c (bsd/IntDvdDec.dvd_dec). If a = d e then c = n e (t1, t2); if c = n q then n a = d c = n (d q) (t3, t5), and n
  cancels (cancel, from mul_eq_zero_nat).
    mul_eq_zero_nat   n m = 0 with n > 0 gives m = 0
    cancel            n x = n y with n > 0 gives x = y
    t1, t2, t3, t4, t5, t6   the coordinate identities
    gdvd_dec          GDvd d a or not
  Lean 4 core plus bsd/IntDvdDec, bsd/GaussNorm. Proofs by hand.
-/
import bsd.IntDvdDec
import bsd.GaussNorm

namespace GaussDvdDec
open LibInt EulerMatch GaussEuclid GaussNorm

/-- **n m = 0 with n > 0 gives m = 0.** -/
theorem mul_eq_zero_nat (n : Nat) (hn : 0 < n) : ∀ m : Int, Int.ofNat n * m = 0 → m = 0
  | Int.ofNat j, h => by
    have e : n * j = 0 := Int.ofNat.inj h
    cases j with
    | zero => rfl
    | succ j' =>
      have hle : n ≤ n * j' + n := LibMod.le_add_l n (n * j')
      have e2 : n * (j' + 1) = n * j' + n := rfl
      rw [← e2, e] at hle
      exact absurd (Nat.lt_of_lt_of_le hn hle) (Nat.lt_irrefl 0)
  | Int.negSucc j, h => by
    have e : Int.negOfNat (n * Nat.succ j) = 0 := h
    have hle : n ≤ n * j + n := LibMod.le_add_l n (n * j)
    have hpos : 0 < n * Nat.succ j := Nat.lt_of_lt_of_le hn hle
    revert e hpos
    generalize n * Nat.succ j = t
    intro e hpos
    cases t with
    | zero => exact absurd hpos (Nat.lt_irrefl 0)
    | succ t' => exact Int.noConfusion e

/-- **n x = n y with n > 0 gives x = y.** -/
theorem cancel (n : Nat) (hn : 0 < n) (x y : Int) (h : Int.ofNat n * x = Int.ofNat n * y) : x = y := by
  have z : Int.ofNat n * (x + -y) = 0 := by
    revert h
    generalize Int.ofNat n = P
    intro h
    calc P * (x + -y) = P * x + -(P * y) := by lib_int
      _ = P * y + -(P * y) := by rw [h]
      _ = 0 := by lib_int
  have z2 := mul_eq_zero_nat n hn _ z
  calc x = (x + -y) + y := by lib_int
    _ = 0 + y := by rw [z2]
    _ = y := by lib_int

theorem t1 (d e : Int × Int) : (gmul (gmul d e) (conj d)).1 = gnormI d * e.1 := by
  show (d.1 * e.1 - d.2 * e.2) * d.1 - (d.1 * e.2 + d.2 * e.1) * -d.2 = (d.1 * d.1 + d.2 * d.2) * e.1
  lib_int

theorem t2 (d e : Int × Int) : (gmul (gmul d e) (conj d)).2 = gnormI d * e.2 := by
  show (d.1 * e.1 - d.2 * e.2) * -d.2 + (d.1 * e.2 + d.2 * e.1) * d.1 = (d.1 * d.1 + d.2 * d.2) * e.2
  lib_int

theorem t3 (d a : Int × Int) : (gmul d (gmul a (conj d))).1 = gnormI d * a.1 := by
  show d.1 * (a.1 * d.1 - a.2 * -d.2) - d.2 * (a.1 * -d.2 + a.2 * d.1) = (d.1 * d.1 + d.2 * d.2) * a.1
  lib_int

theorem t4 (d a : Int × Int) : (gmul d (gmul a (conj d))).2 = gnormI d * a.2 := by
  show d.1 * (a.1 * -d.2 + a.2 * d.1) + d.2 * (a.1 * d.1 - a.2 * -d.2) = (d.1 * d.1 + d.2 * d.2) * a.2
  lib_int

theorem t5 (d : Int × Int) (q1 q2 P : Int) : (gmul d (P * q1, P * q2)).1 = P * (gmul d (q1, q2)).1 := by
  show d.1 * (P * q1) - d.2 * (P * q2) = P * (d.1 * q1 - d.2 * q2)
  lib_int

theorem t6 (d : Int × Int) (q1 q2 P : Int) : (gmul d (P * q1, P * q2)).2 = P * (gmul d (q1, q2)).2 := by
  show d.1 * (P * q2) + d.2 * (P * q1) = P * (d.1 * q2 + d.2 * q1)
  lib_int

/-- **Divisibility by a nonzero Gaussian integer is decided.** -/
theorem gdvd_dec (d a : Int × Int) (n : Nat) (hn : 0 < n) (hd : gnormI d = Int.ofNat n) : GDvd d a ∨ ¬ GDvd d a := by
  cases IntDvdDec.dvd_dec n hn (gmul a (conj d)).1 with
  | inr h1 =>
    refine Or.inr ?_
    intro ⟨e, he⟩
    apply h1
    refine ⟨e.1, ?_⟩
    rw [he, t1, hd]
  | inl h1 =>
    cases IntDvdDec.dvd_dec n hn (gmul a (conj d)).2 with
    | inr h2 =>
      refine Or.inr ?_
      intro ⟨e, he⟩
      apply h2
      refine ⟨e.2, ?_⟩
      rw [he, t2, hd]
    | inl h2 =>
      obtain ⟨q1, hq1⟩ := h1
      obtain ⟨q2, hq2⟩ := h2
      have hc : gmul a (conj d) = (Int.ofNat n * q1, Int.ofNat n * q2) := pe _ _ _ _ hq1 hq2
      have u1 : Int.ofNat n * a.1 = Int.ofNat n * (gmul d (q1, q2)).1 :=
        calc Int.ofNat n * a.1 = gnormI d * a.1 := by rw [hd]
          _ = (gmul d (gmul a (conj d))).1 := (t3 d a).symm
          _ = (gmul d (Int.ofNat n * q1, Int.ofNat n * q2)).1 := by rw [hc]
          _ = Int.ofNat n * (gmul d (q1, q2)).1 := t5 d q1 q2 (Int.ofNat n)
      have u2 : Int.ofNat n * a.2 = Int.ofNat n * (gmul d (q1, q2)).2 :=
        calc Int.ofNat n * a.2 = gnormI d * a.2 := by rw [hd]
          _ = (gmul d (gmul a (conj d))).2 := (t4 d a).symm
          _ = (gmul d (Int.ofNat n * q1, Int.ofNat n * q2)).2 := by rw [hc]
          _ = Int.ofNat n * (gmul d (q1, q2)).2 := t6 d q1 q2 (Int.ofNat n)
      exact Or.inl ⟨(q1, q2), pe _ _ _ _ (cancel n hn _ _ u1) (cancel n hn _ _ u2)⟩

end GaussDvdDec

#print axioms GaussDvdDec.mul_eq_zero_nat
#print axioms GaussDvdDec.cancel
#print axioms GaussDvdDec.t1
#print axioms GaussDvdDec.t2
#print axioms GaussDvdDec.t3
#print axioms GaussDvdDec.t4
#print axioms GaussDvdDec.t5
#print axioms GaussDvdDec.t6
#print axioms GaussDvdDec.gdvd_dec
