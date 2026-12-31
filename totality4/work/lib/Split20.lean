/-
  lib/Split20.lean — T46 shared library (G1547c, discriminant −20): primes dividing t² + 5 are represented by
  f₁ = x² + 5y² or by f₂ = 2x² + 2xy + 3y².

    descend2   f₁(a, b) = 2p ⇒ f₂(·, ·) = p          (a ≡ b mod 2, a = b + 2c: f₁(b + 2c, b) = 2f₂(c, b))
    descend3   f₁(a, b) = 3p ⇒ f₂(·, ·) = p          (a ≡ ±b mod 3, comp22 with f₂(0, 1) = 3)
    descend4   f₁(a, b) = 4p ⇒ f₁(·, ·) = p          (a, b even)
    descend5   f₁(a, b) = 5p ⇒ f₁(·, ·) = p          (5 ∣ a)
    rep_of_root20   p prime, p ∣ t² + 5 ⇒ p = f₁(u, v) or p = f₂(u, v)     (Thue: f₁(a, b) = kp, k ≤ 5)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Genus20

namespace LibSplit20
open LibMod LibGcd LibIntBox LibNormPiA LibNormPiC LibComp20

theorem two_dvd_sub {a b : Int} {k : Int} (h : f1 a b = 2 * k) : IDv ((2 : Nat) : Int) (a - b) := by
  have h2P : LibPrimePow.Prime 2 := LibPrimeB.prime_of_isPrimeB (by decide)
  have hm : IDv ((2 : Nat) : Int) ((a - b) * (a + b)) := ⟨k - 3 * (b * b), by
    have e : (a - b) * (a + b) = f1 a b - 6 * (b * b) := by unfold f1; lib_int
    rw [e, h]; show 2 * k - 6 * (b * b) = 2 * (k - 3 * (b * b)); lib_int⟩
  cases euclid_int h2P.2 hm with
  | inl h' => exact h'
  | inr h' =>
    obtain ⟨c, hc⟩ := h'
    exact ⟨c - b, by
      have e : a - b = (a + b) - 2 * b := by lib_int
      rw [e, hc]; show 2 * c - 2 * b = 2 * (c - b); lib_int⟩

theorem descend2 {p : Nat} {a b : Int} (h : f1 a b = (p : Int) * 2) : ∃ u v : Int, f2 u v = (p : Int) := by
  obtain ⟨c, hc⟩ := two_dvd_sub (k := (p : Int)) (by rw [h]; lib_int)
  have hc' : a - b = 2 * c := hc
  refine ⟨c, b, ?_⟩
  have e : (2 : Int) * f2 c b = 2 * (p : Int) := by
    have ha : a = b + 2 * c := by rw [← hc']; lib_int
    have : f1 a b = 2 * f2 c b := by rw [ha]; unfold f1 f2; lib_int
    rw [← this, h]; lib_int
  exact cancel_int (natCast_ne (p := 2) (by decide)) e

theorem descend4 {p : Nat} {a b : Int} (h : f1 a b = (p : Int) * 4) : ∃ u v : Int, f1 u v = (p : Int) := by
  obtain ⟨c, hc⟩ := two_dvd_sub (k := (p : Int) * 2) (by rw [h]; lib_int)
  have hc' : a - b = 2 * c := hc
  have ha : a = b + 2 * c := by rw [← hc']; lib_int
  have hf2 : f2 c b = (p : Int) * 2 := by
    have e : (2 : Int) * f2 c b = 2 * ((p : Int) * 2) := by
      have : f1 a b = 2 * f2 c b := by rw [ha]; unfold f1 f2; lib_int
      rw [← this, h]; lib_int
    exact cancel_int (natCast_ne (p := 2) (by decide)) e
  have h2P : LibPrimePow.Prime 2 := LibPrimeB.prime_of_isPrimeB (by decide)
  have hb2 : IDv ((2 : Nat) : Int) (b * b) := ⟨(p : Int) - c * c - c * b - b * b, by
    show b * b = 2 * ((p : Int) - c * c - c * b - b * b)
    have e : b * b = f2 c b - 2 * (c * c) - 2 * (c * b) - 2 * (b * b) := by unfold f2; lib_int
    have e2 : f2 c b - 2 * (c * c) - 2 * (c * b) - 2 * (b * b) = (p : Int) * 2 - 2 * (c * c) - 2 * (c * b) - 2 * (b * b) := by rw [hf2]
    exact (e.trans e2).trans (by lib_int)⟩
  obtain ⟨b', hb'⟩ := (euclid_int h2P.2 hb2).elim id id
  have hb'' : b = 2 * b' := hb'
  refine ⟨c + b', b', ?_⟩
  have e : (2 : Int) * f1 (c + b') b' = 2 * (p : Int) := by
    have : f2 c b = 2 * f1 (c + b') b' := by rw [hb'']; unfold f1 f2; lib_int
    rw [← this, hf2]; lib_int
  exact cancel_int (natCast_ne (p := 2) (by decide)) e

theorem descend5 {p : Nat} {a b : Int} (h : f1 a b = (p : Int) * 5) : ∃ u v : Int, f1 u v = (p : Int) := by
  have h5P : LibPrimePow.Prime 5 := LibPrimeB.prime_of_isPrimeB (by decide)
  have ha5 : IDv ((5 : Nat) : Int) (a * a) := ⟨(p : Int) - b * b, by
    have e : a * a = f1 a b - 5 * (b * b) := by unfold f1; lib_int
    rw [e, h]; show (p : Int) * 5 - 5 * (b * b) = 5 * ((p : Int) - b * b); lib_int⟩
  obtain ⟨c, hc⟩ := (euclid_int h5P.2 ha5).elim id id
  have hc' : a = 5 * c := hc
  refine ⟨b, c, ?_⟩
  have e : (5 : Int) * f1 b c = 5 * (p : Int) := by
    have : f1 a b = 5 * f1 b c := by rw [hc']; unfold f1; lib_int
    rw [← this, h]; lib_int
  exact cancel_int (natCast_ne (p := 5) (by decide)) e

theorem descend3 {p : Nat} {a b : Int} (h : f1 a b = (p : Int) * 3) : ∃ u v : Int, f2 u v = (p : Int) := by
  have h3P : LibPrimePow.Prime 3 := LibPrimeB.prime_of_isPrimeB (by decide)
  have hm : IDv ((3 : Nat) : Int) ((b - a) * (b + a)) := ⟨2 * (b * b) - (p : Int), by
    have e : (b - a) * (b + a) = 6 * (b * b) - f1 a b := by unfold f1; lib_int
    rw [e, h]; show 6 * (b * b) - (p : Int) * 3 = 3 * (2 * (b * b) - (p : Int)); lib_int⟩
  have key : ∀ b0 : Int, f1 a b0 = (p : Int) * 3 → IDv ((3 : Nat) : Int) (b0 - a) → ∃ u v : Int, f2 u v = (p : Int) := by
    intro b0 hb0 ⟨v, hv⟩
    have hv' : b0 - a = 3 * v := hv
    refine ⟨b0 - v, v, ?_⟩
    have e : (3 : Int) * f2 (b0 - v) v = 3 * (p : Int) := by
      have c := comp22 (b0 - v) v 0 1
      have e1 : f2 0 1 = 3 := by unfold f2; lib_int
      have e2 : 2 * ((b0 - v) * 0) + (b0 - v) * 1 + v * 0 - 2 * (v * 1) = a := by rw [show a = b0 - 3 * v by rw [← hv']; lib_int]; lib_int
      have e3 : (b0 - v) * 1 + v * 0 + v * 1 = b0 := by lib_int
      rw [e1, e2, e3, hb0] at c
      rw [show (3 : Int) * f2 (b0 - v) v = f2 (b0 - v) v * 3 by lib_int, c]; lib_int
    exact cancel_int (natCast_ne (p := 3) (by decide)) e
  cases euclid_int h3P.2 hm with
  | inl h' => exact key b h h'
  | inr h' =>
    obtain ⟨c, hc⟩ := h'
    have hc' : b + a = 3 * c := hc
    exact key (-b) (by unfold f1 at h ⊢; rw [show -b * -b = b * b by lib_int]; exact h)
      ⟨-c, by show -b - a = 3 * -c; rw [show -b - a = -(b + a) by lib_int, hc']; lib_int⟩

theorem lt_six {p k : Nat} (h : p * k < p * 6) : k < 6 := by
  cases Nat.lt_or_ge k 6 with
  | inl h' => exact h'
  | inr h' => exact absurd (Nat.lt_of_lt_of_le h (Nat.mul_le_mul_left p h')) (Nat.lt_irrefl _)

/-- **Split primes.** p prime, p ∣ t² + 5 ⇒ p = f₁(u, v) or p = f₂(u, v). -/
theorem rep_of_root20 {p : Nat} (hP : LibPrimePow.Prime p) (t : Nat) (ht : IDv (p : Int) ((t : Int) * t + 5)) :
    ∃ u v : Int, f1 u v = (p : Int) ∨ f2 u v = (p : Int) := by
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hP.1
  obtain ⟨a, b, hne, ha, hb, hd⟩ := LibThue.thue p t hp0
  have hs := LibISqrt.isqrt_spec p
  generalize LibISqrt.isqrt p = s at hs ha hb
  have hN : IDv (p : Int) (f1 a b) := idv_eq (idv_lin hd ht (a + (t : Int) * b) (b * b)) (by unfold f1; lib_int)
  have eN : f1 a b = ((a.natAbs * a.natAbs + 5 * (b.natAbs * b.natAbs) : Nat) : Int) := by
    show _ = ((a.natAbs * a.natAbs : Nat) : Int) + 5 * ((b.natAbs * b.natAbs : Nat) : Int)
    rw [← sq_natAbs, ← sq_natAbs]; rfl
  generalize hM : a.natAbs * a.natAbs + 5 * (b.natAbs * b.natAbs) = M at eN
  rw [eN] at hN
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
    have b1 : M ≤ 6 * (s * s) := by
      rw [← hM, show 6 * (s * s) = s * s + 5 * (s * s) by lib_nat]
      exact Nat.add_le_add (Nat.mul_le_mul ha ha) (Nat.mul_le_mul_left 5 (Nat.mul_le_mul hb hb))
    exact Nat.lt_of_le_of_lt b1 (by rw [show p * 6 = 6 * p by lib_nat]; exact Nat.mul_lt_mul_of_pos_left hsp (by decide))
  have hM0 : 0 < M := by
    cases M with
    | succ m => exact Nat.zero_lt_succ m
    | zero =>
      exfalso
      have ha0 : a.natAbs * a.natAbs = 0 := by
        cases e : a.natAbs * a.natAbs with
        | zero => rfl
        | succ w => rw [e, show w + 1 + 5 * (b.natAbs * b.natAbs) = (w + 5 * (b.natAbs * b.natAbs)) + 1 by lib_nat] at hM
                    exact Nat.noConfusion hM
      rw [ha0, Nat.zero_add] at hM
      have hb0 : b.natAbs * b.natAbs = 0 := by
        cases e : b.natAbs * b.natAbs with
        | zero => rfl
        | succ w => rw [e, show 5 * (w + 1) = (5 * w + 4) + 1 by lib_nat] at hM; exact Nat.noConfusion hM
      have a0 := LibSplit11.natAbs_zero (LibTwoSqUniq.zero_of_sq _ ha0)
      have b0 := LibSplit11.natAbs_zero (LibTwoSqUniq.zero_of_sq _ hb0)
      cases hne with
      | inl h => exact h a0
      | inr h => exact h b0
  obtain ⟨k, hk⟩ := idv_natAbs hN
  have hk6 : k < 6 := lt_six (by rw [← show M = p * k from hk]; exact hM6)
  have hMk : f1 a b = (p : Int) * (k : Int) := by
    rw [show f1 a b = ((a.natAbs * a.natAbs + 5 * (b.natAbs * b.natAbs) : Nat) : Int) by
      show _ = ((a.natAbs * a.natAbs : Nat) : Int) + 5 * ((b.natAbs * b.natAbs : Nat) : Int)
      rw [← sq_natAbs, ← sq_natAbs]; rfl, hM, show M = p * k from hk]; rfl
  match k, hk6, hMk with
  | 0, _, _ => exfalso; rw [show M = p * 0 from hk, Nat.mul_zero] at hM0; exact Nat.lt_irrefl 0 hM0
  | 1, _, h1 => exact ⟨a, b, Or.inl (by rw [show f1 a b = (p : Int) * 1 from h1]; lib_int)⟩
  | 2, _, h2 => obtain ⟨u, v, e⟩ := descend2 (show f1 a b = (p : Int) * 2 from h2); exact ⟨u, v, Or.inr e⟩
  | 3, _, h3 => obtain ⟨u, v, e⟩ := descend3 (show f1 a b = (p : Int) * 3 from h3); exact ⟨u, v, Or.inr e⟩
  | 4, _, h4 => obtain ⟨u, v, e⟩ := descend4 (show f1 a b = (p : Int) * 4 from h4); exact ⟨u, v, Or.inl e⟩
  | 5, _, h5 => obtain ⟨u, v, e⟩ := descend5 (show f1 a b = (p : Int) * 5 from h5); exact ⟨u, v, Or.inl e⟩
  | k + 6, h, _ => exact absurd h (fun h' => Nat.lt_irrefl 6 (Nat.lt_of_le_of_lt (Nat.le_add_left 6 k) h'))

end LibSplit20

#print axioms LibSplit20.descend2
#print axioms LibSplit20.descend3
#print axioms LibSplit20.descend4
#print axioms LibSplit20.descend5
#print axioms LibSplit20.rep_of_root20

#print axioms LibSplit20.two_dvd_sub
#print axioms LibSplit20.lt_six
