/-
  lib/Split35.lean — T46 shared library (G1561, discriminant −35 = 1 − 4·3², class number 2): odd primes dividing
  t² + t + 9 are represented by f₁ = x² + xy + 9y² or by f₂ = 3x² + xy + 3y² (LibPairSymA with qN = 2).

    two_inert     2 ∣ f₁(a, b) ⇒ 2 ∣ a, 2 ∣ b                      (2 is inert)
    halve         f₁(a, b) = 2N ⇒ 2 f₁(a′, b′) = N
    rep_of_root35   p odd prime, p ∣ t² + t + 9 ⇒ p = f₁(u, v) or f₂(u, v)
                    (Thue: f₁(a, b) = kp, k ≤ 10; k = 3, 9: desc_q1/desc_q2, k = 5, 7: desc_m/desc_p, k even: halve)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.RamSym
import lib.Split11

namespace LibSplit35
open LibMod LibGcd LibIntBox LibNormPiA LibNormPiC LibSplit11 LibPairSymA LibRamSym

theorem Q3 : Qc 2 = 3 := rfl

theorem two_inert {a b : Int} (h : IDv (2 : Int) (f1q (Qc 2) a b)) : IDv (2 : Int) a ∧ IDv (2 : Int) b := by
  obtain ⟨k, hk⟩ := int_parity a
  obtain ⟨l, hl⟩ := int_parity b
  obtain ⟨c, hc⟩ := h
  rcases hk with hk | hk <;> rcases hl with hl | hl
  · exact ⟨⟨k, hk⟩, ⟨l, hl⟩⟩
  · exfalso
    exact not_two_odd (2 * (k * k) + k * (2 * l + 1) + 9 * (2 * (l * l) + 2 * l) + 4) ⟨c, by
      rw [← hc, hk, hl]; unfold f1q; rw [Q3]; lib_int⟩
  · exfalso
    exact not_two_odd (2 * (k * k) + 2 * k + l * (2 * k + 1) + 18 * (l * l)) ⟨c, by
      rw [← hc, hk, hl]; unfold f1q; rw [Q3]; lib_int⟩
  · exfalso
    exact not_two_odd (2 * (k * k) + 2 * k + (2 * (k * l) + k + l) + 9 * (2 * (l * l) + 2 * l) + 5) ⟨c, by
      rw [← hc, hk, hl]; unfold f1q; rw [Q3]; lib_int⟩

theorem halve {a b N : Int} (h : f1q (Qc 2) a b = 2 * N) : ∃ a' b' : Int, 2 * f1q (Qc 2) a' b' = N := by
  obtain ⟨⟨a', ha⟩, ⟨b', hb⟩⟩ := two_inert ⟨N, h⟩
  refine ⟨a', b', cancel_int (p := 2) (by decide) ?_⟩
  rw [← h, ha, hb]; unfold f1q; lib_int

theorem odd_contra {p : Nat} (h2 : ¬ 2 ∣ p) {X c i : Int} (hc : c = 2 * i + 1) (h : 2 * X = c * (p : Int)) : False := by
  obtain ⟨j, hj⟩ := int_parity (p : Int)
  rcases hj with hj | hj
  · exact h2 (idv_natAbs (show IDv ((2 : Nat) : Int) (p : Int) from ⟨j, hj⟩))
  · exact not_two_odd (i * (2 * j + 1) + j) ⟨X, by rw [h, hc, hj]; lib_int⟩

theorem P3 : LibPrimePow.Prime 3 := LibPrimeB.prime_of_isPrimeB (by decide)
theorem P5 : LibPrimePow.Prime 5 := LibPrimeB.prime_of_isPrimeB (by decide)
theorem P7 : LibPrimePow.Prime 7 := LibPrimeB.prime_of_isPrimeB (by decide)

theorem lt_eleven {p k : Nat} (h : p * k < p * 11) : k < 11 := by
  cases Nat.lt_or_ge k 11 with
  | inl h' => exact h'
  | inr h' => exact absurd (Nat.lt_of_lt_of_le h (Nat.mul_le_mul_left p h')) (Nat.lt_irrefl _)

theorem rep_of_root35 {p : Nat} (hP : LibPrimePow.Prime p) (h2 : ¬ 2 ∣ p) (t : Nat)
    (ht : IDv (p : Int) ((t : Int) * t + t + 9)) : ∃ u v : Int, f1q (Qc 2) u v = (p : Int) ∨ f2q (Qc 2) u v = (p : Int) := by
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hP.1
  obtain ⟨a, b, hne, ha, hb, hd⟩ := LibThue.thue p t hp0
  have hs := LibISqrt.isqrt_spec p
  generalize LibISqrt.isqrt p = s at hs ha hb
  have hN : IDv (p : Int) (f1q (Qc 2) a b) := idv_eq (idv_lin hd ht (a + (t : Int) * b + b) (b * b)) (by
    unfold f1q; rw [Q3]; lib_int)
  have i4 : 4 * f1q (Qc 2) a b = (((2 * a + b).natAbs * (2 * a + b).natAbs + 35 * (b.natAbs * b.natAbs) : Nat) : Int) := by
    show _ = (((2 * a + b).natAbs * (2 * a + b).natAbs : Nat) : Int) + 35 * ((b.natAbs * b.natAbs : Nat) : Int)
    rw [← sq_natAbs, ← sq_natAbs]; unfold f1q; rw [Q3]; lib_int
  obtain ⟨M, hM⟩ := nat_of_four i4
  rw [hM] at i4 hN
  have n4 := Int.ofNat.inj i4
  have i2 : ((2 * M + (a - b).natAbs * (a - b).natAbs : Nat) : Int) = ((3 * (a.natAbs * a.natAbs) + 19 * (b.natAbs * b.natAbs) : Nat) : Int) := by
    show 2 * (M : Int) + (((a - b).natAbs * (a - b).natAbs : Nat) : Int) = 3 * ((a.natAbs * a.natAbs : Nat) : Int) + 19 * ((b.natAbs * b.natAbs : Nat) : Int)
    rw [← sq_natAbs, ← sq_natAbs, ← sq_natAbs, ← hM]; unfold f1q; rw [Q3]; lib_int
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
  have hM11 : M < p * 11 := by
    have b1 : 2 * M ≤ 22 * (s * s) := Nat.le_trans (Nat.le_add_right _ _) (by
      rw [n2, show 22 * (s * s) = 3 * (s * s) + 19 * (s * s) by lib_nat]
      exact Nat.add_le_add (Nat.mul_le_mul_left 3 (Nat.mul_le_mul ha ha)) (Nat.mul_le_mul_left 19 (Nat.mul_le_mul hb hb)))
    have b2 : 2 * M < 2 * (p * 11) := Nat.lt_of_le_of_lt b1 (by
      rw [show 2 * (p * 11) = 22 * p by lib_nat]; exact Nat.mul_lt_mul_of_pos_left hsp (by decide))
    cases Nat.lt_or_ge M (p * 11) with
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
          rw [e, show (2 * a + b).natAbs * (2 * a + b).natAbs + 35 * (w + 1)
            = ((2 * a + b).natAbs * (2 * a + b).natAbs + 35 * w + 34) + 1 by lib_nat] at n4
          exact Nat.noConfusion n4
      have b0 := natAbs_zero (LibTwoSqUniq.zero_of_sq _ hb0)
      rw [hb0, show (2 * a + b).natAbs * (2 * a + b).natAbs + 35 * 0 = (2 * a + b).natAbs * (2 * a + b).natAbs by lib_nat] at n4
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
  have hk11 : k < 11 := lt_eleven (by rw [← show M = p * k from hk]; exact hM11)
  have hMk : f1q (Qc 2) a b = (p : Int) * (k : Int) := by rw [hM, show M = p * k from hk]; rfl
  match k, hk11, hMk with
  | 0, _, _ => exfalso; rw [show M = p * 0 from hk, Nat.mul_zero] at hM0; exact Nat.lt_irrefl 0 hM0
  | 1, _, h1 =>
    have h1 : f1q (Qc 2) a b = (p : Int) * 1 := h1
    exact ⟨a, b, Or.inl (by rw [h1]; lib_int)⟩
  | 2, _, h' =>
    have h' : f1q (Qc 2) a b = (p : Int) * 2 := h'
    obtain ⟨a', b', e⟩ := halve (a := a) (b := b) (N := (p : Int)) (by rw [h']; lib_int)
    exact absurd (odd_contra h2 (X := f1q (Qc 2) a' b') (c := 1) (i := 0) rfl (by rw [← e]; lib_int)) id
  | 3, _, h' =>
    have h' : f1q (Qc 2) a b = (p : Int) * 3 := h'
    obtain ⟨u, v, e⟩ := desc_q1 (qN := 2) P3 (a := a) (b := b) (m := (p : Int)) (by rw [h', Q3]; lib_int)
    exact ⟨u, v, Or.inr e⟩
  | 4, _, h' =>
    have h' : f1q (Qc 2) a b = (p : Int) * 4 := h'
    obtain ⟨a', b', e⟩ := halve (a := a) (b := b) (N := 2 * (p : Int)) (by rw [h']; lib_int)
    exact ⟨a', b', Or.inl (cancel_int (p := 2) (by decide) (by rw [e]))⟩
  | 5, _, h' =>
    have h' : f1q (Qc 2) a b = (p : Int) * 5 := h'
    obtain ⟨u, v, e⟩ := desc_m (qN := 2) (L := 5) (by rw [Q3]; rfl) P5 (x := a) (y := b) (m := (p : Int)) (by rw [h', show ((5 : Nat) : Int) = 5 from rfl]; lib_int)
    exact ⟨u, v, Or.inr e⟩
  | 6, _, h' =>
    have h' : f1q (Qc 2) a b = (p : Int) * 6 := h'
    obtain ⟨a', b', e⟩ := halve (a := a) (b := b) (N := 3 * (p : Int)) (by rw [h']; lib_int)
    exact absurd (odd_contra h2 (X := f1q (Qc 2) a' b') (c := 3) (i := 1) rfl (by rw [← e])) id
  | 7, _, h' =>
    have h' : f1q (Qc 2) a b = (p : Int) * 7 := h'
    obtain ⟨u, v, e⟩ := desc_p (qN := 2) (L := 7) (by rw [Q3]; rfl) P7 (x := a) (y := b) (m := (p : Int)) (by rw [h', show ((7 : Nat) : Int) = 7 from rfl]; lib_int)
    exact ⟨u, v, Or.inr e⟩
  | 8, _, h' =>
    have h' : f1q (Qc 2) a b = (p : Int) * 8 := h'
    obtain ⟨a', b', e⟩ := halve (a := a) (b := b) (N := 4 * (p : Int)) (by rw [h']; lib_int)
    obtain ⟨a'', b'', e'⟩ := halve (a := a') (b := b') (N := (p : Int)) (cancel_int (p := 2) (by decide) (by rw [e]; lib_int))
    exact absurd (odd_contra h2 (X := f1q (Qc 2) a'' b'') (c := 1) (i := 0) rfl (by rw [← e']; lib_int)) id
  | 9, _, h' =>
    have h' : f1q (Qc 2) a b = (p : Int) * 9 := h'
    obtain ⟨u, v, e⟩ := desc_q1 (qN := 2) P3 (a := a) (b := b) (m := 3 * (p : Int)) (by rw [h', Q3]; lib_int)
    obtain ⟨u', v', e'⟩ := desc_q2 (qN := 2) P3 (a := u) (b := v) (m := (p : Int)) (by rw [e, Q3])
    exact ⟨u', v', Or.inl e'⟩
  | 10, _, h' =>
    have h' : f1q (Qc 2) a b = (p : Int) * 10 := h'
    obtain ⟨a', b', e⟩ := halve (a := a) (b := b) (N := 5 * (p : Int)) (by rw [h']; lib_int)
    exact absurd (odd_contra h2 (X := f1q (Qc 2) a' b') (c := 5) (i := 2) rfl (by rw [← e])) id
  | k + 11, h, _ => exact absurd h (fun h' => Nat.lt_irrefl 11 (Nat.lt_of_le_of_lt (Nat.le_add_left 11 k) h'))

end LibSplit35

#print axioms LibSplit35.two_inert
#print axioms LibSplit35.halve
#print axioms LibSplit35.rep_of_root35

#print axioms LibSplit35.Q3
#print axioms LibSplit35.odd_contra
#print axioms LibSplit35.P3
#print axioms LibSplit35.P5
#print axioms LibSplit35.P7
#print axioms LibSplit35.lt_eleven
