/-
  lib/Split15.lean — T46 shared library (G1557a, discriminant −15, class number 2): primes dividing t² + t + 4
  are represented by f₁ = x² + xy + 4y² (principal) or by f₂ = 2x² + xy + 2y².

    half1      f₁(a, b) = 2m ⇒ f₂(·, ·) = m        (a even: f₁(2k, b) = 2f₂(k, b);  a, b odd: f₁(2c − b, b) = 2f₂(c, −b))
    half2      f₂(a, b) = 2m ⇒ f₁(·, ·) = m        (f₂(2k, b) = 2f₁(b, k),  f₂(a, 2l) = 2f₁(a, l))
    three      f₁(a, b) = 3m ⇒ f₂(·, ·) = m        (3 ∣ 2a + b, b = a + 3c: f₁(a, b) = 3f₂(a + 2c, c))
    four       f₁(a, b) = 4m ⇒ f₁(·, ·) = m        (half1 then half2)
    five       f₁(a, b) = 5m ⇒ f₂(·, ·) = m        (2a + b = 5e: f₁(a, b) = 5f₂(3e − a, a − 2e))
    rep_of_root15   p prime, p ∣ t² + t + 4 ⇒ p = f₁(u, v) or p = f₂(u, v)     (Thue: f₁(a, b) = kp, k ≤ 5)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Split11

namespace LibSplit15
open LibMod LibGcd LibIntBox LibNormPiA LibNormPiC LibSplit11

def f1 (x y : Int) : Int := x * x + x * y + 4 * (y * y)
def f2 (x y : Int) : Int := 2 * (x * x) + x * y + 2 * (y * y)

theorem P3 : LibPrimePow.Prime 3 := LibPrimeB.prime_of_isPrimeB (by decide)
theorem P5 : LibPrimePow.Prime 5 := LibPrimeB.prime_of_isPrimeB (by decide)

theorem half1 {a b m : Int} (h : f1 a b = 2 * m) : ∃ u v : Int, f2 u v = m := by
  obtain ⟨k, hk⟩ := int_parity a
  obtain ⟨l, hl⟩ := int_parity b
  rcases hk with hk | hk
  · refine ⟨k, b, cancel_int (p := 2) (by decide) ?_⟩
    rw [← h, hk]; unfold f1 f2; lib_int
  · rcases hl with hl | hl
    · exfalso
      apply not_two_odd (2 * (k * k) + 2 * k + 2 * (k * l) + l + 8 * (l * l))
      refine ⟨m, ?_⟩
      rw [← h, hk, hl]; unfold f1; lib_int
    · refine ⟨k + l + 1, -b, cancel_int (p := 2) (by decide) ?_⟩
      rw [← h, hk, hl]; unfold f1 f2; lib_int

theorem half2 {a b m : Int} (h : f2 a b = 2 * m) : ∃ u v : Int, f1 u v = m := by
  obtain ⟨k, hk⟩ := int_parity a
  obtain ⟨l, hl⟩ := int_parity b
  rcases hk with hk | hk
  · refine ⟨b, k, cancel_int (p := 2) (by decide) ?_⟩
    rw [← h, hk]; unfold f1 f2; lib_int
  · rcases hl with hl | hl
    · refine ⟨a, l, cancel_int (p := 2) (by decide) ?_⟩
      rw [← h, hl]; unfold f1 f2; lib_int
    · exfalso
      apply not_two_odd (4 * (k * k) + 4 * k + 2 * (k * l) + k + l + 4 * (l * l) + 4 * l + 2)
      refine ⟨m, ?_⟩
      rw [← h, hk, hl]; unfold f2; lib_int

theorem three {a b m : Int} (h : f1 a b = 3 * m) : ∃ u v : Int, f2 u v = m := by
  have hsq : IDv ((3 : Nat) : Int) ((2 * a + b) * (2 * a + b)) :=
    ⟨4 * m - 5 * (b * b), by
      show _ = (3 : Int) * (4 * m - 5 * (b * b))
      rw [show (3 : Int) * (4 * m - 5 * (b * b)) = 4 * (3 * m) - 15 * (b * b) by lib_int, ← h]; unfold f1; lib_int⟩
  obtain ⟨e, he⟩ := (euclid_int P3.2 hsq).elim id id
  have he' : 2 * a + b = 3 * e := he
  have hb : b = a + 3 * (e - a) := by
    have : b = (2 * a + b) - 2 * a := by lib_int
    rw [this, he']; lib_int
  refine ⟨a + 2 * (e - a), e - a, cancel_int (p := 3) (by decide) ?_⟩
  rw [← h, hb]; unfold f1 f2; lib_int

theorem five {a b m : Int} (h : f1 a b = 5 * m) : ∃ u v : Int, f2 u v = m := by
  have hsq : IDv ((5 : Nat) : Int) ((2 * a + b) * (2 * a + b)) :=
    ⟨4 * m - 3 * (b * b), by
      show _ = (5 : Int) * (4 * m - 3 * (b * b))
      rw [show (5 : Int) * (4 * m - 3 * (b * b)) = 4 * (5 * m) - 15 * (b * b) by lib_int, ← h]; unfold f1; lib_int⟩
  obtain ⟨e, he⟩ := (euclid_int P5.2 hsq).elim id id
  have he' : 2 * a + b = 5 * e := he
  have hb : b = 5 * e - 2 * a := by
    have : b = (2 * a + b) - 2 * a := by lib_int
    rw [this, he']
  refine ⟨3 * e - a, a - 2 * e, cancel_int (p := 5) (by decide) ?_⟩
  rw [← h, hb]; unfold f1 f2; lib_int

theorem four {a b m : Int} (h : f1 a b = 4 * m) : ∃ u v : Int, f1 u v = m := by
  obtain ⟨u, v, huv⟩ := half1 (m := 2 * m) (by rw [h]; lib_int)
  exact half2 huv

theorem lt_six {p k : Nat} (h : p * k < p * 6) : k < 6 := by
  cases Nat.lt_or_ge k 6 with
  | inl h' => exact h'
  | inr h' => exact absurd (Nat.lt_of_lt_of_le h (Nat.mul_le_mul_left p h')) (Nat.lt_irrefl _)

theorem rep_of_root15 {p : Nat} (hP : LibPrimePow.Prime p) (t : Nat)
    (ht : IDv (p : Int) ((t : Int) * t + t + 4)) : ∃ u v : Int, f1 u v = (p : Int) ∨ f2 u v = (p : Int) := by
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hP.1
  obtain ⟨a, b, hne, ha, hb, hd⟩ := LibThue.thue p t hp0
  have hs := LibISqrt.isqrt_spec p
  generalize LibISqrt.isqrt p = s at hs ha hb
  have hN : IDv (p : Int) (f1 a b) := idv_eq (idv_lin hd ht (a + (t : Int) * b + b) (b * b)) (by
    unfold f1; lib_int)
  have i4 : 4 * f1 a b = (((2 * a + b).natAbs * (2 * a + b).natAbs + 15 * (b.natAbs * b.natAbs) : Nat) : Int) := by
    show _ = (((2 * a + b).natAbs * (2 * a + b).natAbs : Nat) : Int) + 15 * ((b.natAbs * b.natAbs : Nat) : Int)
    rw [← sq_natAbs, ← sq_natAbs]; unfold f1; lib_int
  obtain ⟨M, hM⟩ := nat_of_four i4
  rw [hM] at i4 hN
  have n4 := Int.ofNat.inj i4
  have i2 : ((2 * M + (a - b).natAbs * (a - b).natAbs : Nat) : Int) = ((3 * (a.natAbs * a.natAbs) + 9 * (b.natAbs * b.natAbs) : Nat) : Int) := by
    show 2 * (M : Int) + (((a - b).natAbs * (a - b).natAbs : Nat) : Int) = 3 * ((a.natAbs * a.natAbs : Nat) : Int) + 9 * ((b.natAbs * b.natAbs : Nat) : Int)
    rw [← sq_natAbs, ← sq_natAbs, ← sq_natAbs, ← hM]; unfold f1; lib_int
  have n2 := Int.ofNat.inj i2
  have hsp : s * s < p := by
    cases Nat.lt_or_ge (s * s) p with
    | inl h => exact h
    | inr h =>
      exfalso
      have e : s * s = p := Nat.le_antisymm hs.1 h
      cases hP.2 s ⟨s, e.symm⟩ with
      | inl h1 => rw [h1] at e; rw [← e] at hP; exact Nat.lt_irrefl 1 hP.1
      | inr h1 =>
        rw [h1] at e
        have : p = 1 := Nat.eq_of_mul_eq_mul_left hp0 (by rw [e]; lib_nat)
        rw [this] at hP; exact Nat.lt_irrefl 1 hP.1
  have hM6 : M < p * 6 := by
    have b1 : 2 * M ≤ 12 * (s * s) := Nat.le_trans (Nat.le_add_right _ _) (by
      rw [n2, show 12 * (s * s) = 3 * (s * s) + 9 * (s * s) by lib_nat]
      exact Nat.add_le_add (Nat.mul_le_mul_left 3 (Nat.mul_le_mul ha ha)) (Nat.mul_le_mul_left 9 (Nat.mul_le_mul hb hb)))
    have b2 : 2 * M < 2 * (p * 6) := Nat.lt_of_le_of_lt b1 (by
      rw [show 2 * (p * 6) = 12 * p by lib_nat]; exact Nat.mul_lt_mul_of_pos_left hsp (by decide))
    cases Nat.lt_or_ge M (p * 6) with
    | inl h => exact h
    | inr h => exact absurd (Nat.lt_of_lt_of_le b2 (Nat.mul_le_mul_left 2 h)) (Nat.lt_irrefl _)
  have hM0 : 0 < M := by
    cases M with
    | succ m => exact Nat.zero_lt_succ m
    | zero =>
      exfalso
      have z : (4 * 0 : Nat) = 0 := rfl
      rw [z] at n4
      have hb0 : b.natAbs * b.natAbs = 0 := by
        cases e : b.natAbs * b.natAbs with
        | zero => rfl
        | succ w =>
          rw [e, show (2 * a + b).natAbs * (2 * a + b).natAbs + 15 * (w + 1)
            = ((2 * a + b).natAbs * (2 * a + b).natAbs + 15 * w + 14) + 1 by lib_nat] at n4
          exact Nat.noConfusion n4
      have b0 := natAbs_zero (LibTwoSqUniq.zero_of_sq _ hb0)
      rw [hb0, show (2 * a + b).natAbs * (2 * a + b).natAbs + 15 * 0 = (2 * a + b).natAbs * (2 * a + b).natAbs by lib_nat] at n4
      have a0 := natAbs_zero (LibTwoSqUniq.zero_of_sq _ n4.symm)
      rw [b0] at a0 hne
      have : a = 0 := by
        have h2a : (2 : Int) * a = 0 := by rw [← a0]; lib_int
        cases LibInt.int_noZD 2 a h2a with
        | inl h => exact absurd h (natCast_ne (p := 2) (by decide))
        | inr h => exact h
      cases hne with
      | inl h => exact h this
      | inr h => exact h rfl
  obtain ⟨k, hk⟩ := idv_natAbs hN
  have hk6 : k < 6 := lt_six (by rw [← show M = p * k from hk]; exact hM6)
  have hMk : f1 a b = (p : Int) * (k : Int) := by rw [hM, show M = p * k from hk]; rfl
  match k, hk6, hMk with
  | 0, _, _ => exfalso; rw [show M = p * 0 from hk, Nat.mul_zero] at hM0; exact Nat.lt_irrefl 0 hM0
  | 1, _, h1 =>
    have h1 : f1 a b = (p : Int) * 1 := h1
    exact ⟨a, b, Or.inl (by rw [h1]; lib_int)⟩
  | 2, _, h2 =>
    have h2 : f1 a b = (p : Int) * 2 := h2
    obtain ⟨u, v, e⟩ := half1 (m := (p : Int)) (by rw [h2]; lib_int)
    exact ⟨u, v, Or.inr e⟩
  | 3, _, h3 =>
    have h3 : f1 a b = (p : Int) * 3 := h3
    obtain ⟨u, v, e⟩ := three (m := (p : Int)) (by rw [h3]; lib_int)
    exact ⟨u, v, Or.inr e⟩
  | 4, _, h4 =>
    have h4 : f1 a b = (p : Int) * 4 := h4
    obtain ⟨u, v, e⟩ := four (m := (p : Int)) (by rw [h4]; lib_int)
    exact ⟨u, v, Or.inl e⟩
  | 5, _, h5 =>
    have h5 : f1 a b = (p : Int) * 5 := h5
    obtain ⟨u, v, e⟩ := five (m := (p : Int)) (by rw [h5]; lib_int)
    exact ⟨u, v, Or.inr e⟩
  | k + 6, h, _ => exact absurd h (fun h' => Nat.lt_irrefl 6 (Nat.lt_of_le_of_lt (Nat.le_add_left 6 k) h'))

end LibSplit15

#print axioms LibSplit15.half1
#print axioms LibSplit15.half2
#print axioms LibSplit15.three
#print axioms LibSplit15.five
#print axioms LibSplit15.four
#print axioms LibSplit15.rep_of_root15

#print axioms LibSplit15.P3
#print axioms LibSplit15.P5
#print axioms LibSplit15.lt_six
