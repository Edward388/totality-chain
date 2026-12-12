/-
  lang/Euc5Box — T49 (ℓ = 5, factorization step 2): **balanced associates lie in a box**. Every x with N(x) = n has
  a unit multiple y = xw with N(y) = n and |y_i| ≤ 10n: T(y)² ≤ 5n (Euc5Bal) gives T(y) ≤ 5n, and 2T(y) is a sum of
  squares containing y_0², …, y_3² (Euc5Form.t5_pairs).
    nq_mul, unit_norm, le_sq, sum10, box
  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import lang.Euc5Bal

namespace Euc5Box

open Euc5Form Euc5Bal

theorem nq_mul : ∀ x y : Int × Int × Int × Int, Nq ((Cyclo5.cyc5 LibInt.intR).mul x y) = Nq x * Nq y
  | (a0, a1, a2, a3), (b0, b1, b2, b3) => Euc5Norm.n5_mul a0 a1 a2 a3 b0 b1 b2 b3

theorem nat_one (p q : Nat) (h : p * q = 1) : p = 1 := by
  cases p with
  | zero => exact Nat.noConfusion ((Nat.zero_mul q).symm.trans h)
  | succ p' =>
    cases q with
    | zero => exact Nat.noConfusion ((Nat.mul_zero (p' + 1)).symm.trans h)
    | succ q' =>
      have e : p' * q' + p' + q' = 0 := Nat.succ.inj ((show p' * q' + p' + q' + 1 = (p' + 1) * (q' + 1) by lib_nat).trans h)
      exact congrArg (fun z => z + 1) (HasseDavenport.nat_sum_zero _ _ (HasseDavenport.nat_sum_zero _ _ e).1).2

theorem unit_norm (w w' : Int × Int × Int × Int) (h : (Cyclo5.cyc5 LibInt.intR).mul w w' = (Cyclo5.cyc5 LibInt.intR).one) : Nq w = 1 :=
  match Euc5Pos.n5_nat w.1 w.2.1 w.2.2.1 w.2.2.2, Euc5Pos.n5_nat w'.1 w'.2.1 w'.2.2.1 w'.2.2.2 with
  | ⟨p, hp⟩, ⟨q, hq⟩ => by
    have e := nq_mul w w'
    rw [h] at e
    have e1 : Nq (Cyclo5.cyc5 LibInt.intR).one = 1 := by
      show N5 1 0 0 0 = 1
      unfold N5
      lib_int
    rw [e1] at e
    have e2 : Int.ofNat (p * q) = Int.ofNat 1 := by
      show Int.ofNat p * Int.ofNat q = 1
      rw [← hp, ← hq]
      exact e.symm
    show N5 w.1 w.2.1 w.2.2.1 w.2.2.2 = 1
    rw [hp, nat_one p q (Int.ofNat.inj e2)]
    all_goals exact rfl

theorem le_sq : ∀ a : Nat, a ≤ a * a
  | 0 => Nat.le_refl 0
  | a + 1 => Nat.le.intro (show a + 1 + (a * a + a) = (a + 1) * (a + 1) by lib_nat)

theorem sum10 (s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 : Nat) :
    s4 ≤ s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10 ∧ s7 ≤ s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10 ∧
    s9 ≤ s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10 ∧ s10 ≤ s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10 :=
  ⟨Nat.le.intro (show s4 + (s1 + s2 + s3 + s5 + s6 + s7 + s8 + s9 + s10) = _ by lib_nat),
   Nat.le.intro (show s7 + (s1 + s2 + s3 + s4 + s5 + s6 + s8 + s9 + s10) = _ by lib_nat),
   Nat.le.intro (show s9 + (s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s10) = _ by lib_nat),
   Nat.le.intro (show s10 + (s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9) = _ by lib_nat)⟩

/-- the coordinate bound for a balanced element. -/
theorem coords : ∀ (y : Int × Int × Int × Int) (n m : Nat), Nq y = Int.ofNat n →
    5 * Nq y = Tq y * Tq y + Int.ofNat m →
    Int.natAbs y.1 ≤ 10 * n ∧ Int.natAbs y.2.1 ≤ 10 * n ∧ Int.natAbs y.2.2.1 ≤ 10 * n ∧ Int.natAbs y.2.2.2 ≤ 10 * n
  | (a, b, c, d), n, m, hn, hm =>
    match Euc5Ord.sq_nat (a - b), Euc5Ord.sq_nat (a - c), Euc5Ord.sq_nat (a - d),
      Euc5Ord.sq_nat (b - c), Euc5Ord.sq_nat (b - d), Euc5Ord.sq_nat (c - d) with
    | ⟨m1, h1⟩, ⟨m2, h2⟩, ⟨m3, h3⟩, ⟨m5, h5⟩, ⟨m6, h6⟩, ⟨m8, h8⟩ =>
      match Euc5Near.two_t (T5 a b c d) (m1 * m1 + m2 * m2 + m3 * m3 + Int.natAbs a * Int.natAbs a + m5 * m5 + m6 * m6
          + Int.natAbs b * Int.natAbs b + m8 * m8 + Int.natAbs c * Int.natAbs c + Int.natAbs d * Int.natAbs d) (by
          rw [t5_pairs, h1, h2, h3, ← GaussEuclid.nas a, h5, h6, ← GaussEuclid.nas b, h8, ← GaussEuclid.nas c,
            ← GaussEuclid.nas d]
          all_goals exact rfl) with
      | ⟨t, ht, h2t⟩ => by
        have e : 5 * n = t * t + m := Int.ofNat.inj (show 5 * Int.ofNat n = Int.ofNat t * Int.ofNat t + Int.ofNat m by
          rw [← hn]
          have hm' : 5 * Nq (a, b, c, d) = T5 a b c d * T5 a b c d + Int.ofNat m := hm
          rw [hm', ht])
        have ht5 : t ≤ 5 * n := Nat.le_trans (le_sq t) (Nat.le_trans (Nat.le_add_right (t * t) m) (Nat.le_of_eq e.symm))
        have h2 : 2 * t ≤ 10 * n := by
          rw [show 10 * n = 2 * (5 * n) by lib_nat]
          exact Nat.mul_le_mul_left 2 ht5
        have S := sum10 (m1 * m1) (m2 * m2) (m3 * m3) (Int.natAbs a * Int.natAbs a) (m5 * m5) (m6 * m6)
          (Int.natAbs b * Int.natAbs b) (m8 * m8) (Int.natAbs c * Int.natAbs c) (Int.natAbs d * Int.natAbs d)
        rw [← h2t] at S
        exact ⟨Nat.le_trans (le_sq _) (Nat.le_trans S.1 h2), Nat.le_trans (le_sq _) (Nat.le_trans S.2.1 h2),
          Nat.le_trans (le_sq _) (Nat.le_trans S.2.2.1 h2), Nat.le_trans (le_sq _) (Nat.le_trans S.2.2.2 h2)⟩

/-- **Every x of norm n has a unit multiple with coordinates in [−10n, 10n].** -/
theorem box (x : Int × Int × Int × Int) (n : Nat) (hn : Nq x = Int.ofNat n) :
    ∃ w w' : Int × Int × Int × Int, (Cyclo5.cyc5 LibInt.intR).mul w w' = (Cyclo5.cyc5 LibInt.intR).one ∧ Nq ((Cyclo5.cyc5 LibInt.intR).mul x w) = Int.ofNat n ∧
      Int.natAbs ((Cyclo5.cyc5 LibInt.intR).mul x w).1 ≤ 10 * n ∧ Int.natAbs ((Cyclo5.cyc5 LibInt.intR).mul x w).2.1 ≤ 10 * n ∧
      Int.natAbs ((Cyclo5.cyc5 LibInt.intR).mul x w).2.2.1 ≤ 10 * n ∧ Int.natAbs ((Cyclo5.cyc5 LibInt.intR).mul x w).2.2.2 ≤ 10 * n :=
  match bal_all x with
  | ⟨w, w', hw, m, hm⟩ =>
    have hny : Nq ((Cyclo5.cyc5 LibInt.intR).mul x w) = Int.ofNat n := by
      rw [nq_mul, hn, unit_norm w w' hw]
      all_goals lib_int
    ⟨w, w', hw, hny, coords _ n m hny hm⟩

end Euc5Box

#print axioms Euc5Box.nq_mul
#print axioms Euc5Box.nat_one
#print axioms Euc5Box.unit_norm
#print axioms Euc5Box.le_sq
#print axioms Euc5Box.sum10
#print axioms Euc5Box.coords
#print axioms Euc5Box.box
