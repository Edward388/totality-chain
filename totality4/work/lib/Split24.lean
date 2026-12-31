/-
  lib/Split24.lean — T46 shared library (G1552b, discriminant −24): primes dividing t² + 6 are represented by
  g₁ = x² + 6y² or by g₂ = 2x² + 3y².

    descend2..6     g₁(a, b) = kp ⇒ p = g₂ (k = 2, 3, 5) or g₁ (k = 4, 6)     (k = 5: comp22 with g₂(1, 1) = 5)
    rep_of_root24   p prime, p ∣ t² + 6 ⇒ p = g₁(u, v) or p = g₂(u, v)            (Thue: g₁(a, b) = kp, k ≤ 6)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Comp24
import lib.Split20

namespace LibSplit24
open LibMod LibGcd LibIntBox LibNormPiA LibNormPiC LibComp24

theorem dvd_sq {q : Nat} (hq : LibPrimePow.Prime q) {a : Int} (h : IDv (q : Int) (a * a)) : IDv (q : Int) a :=
  (euclid_int hq.2 h).elim id id

theorem P2 : LibPrimePow.Prime 2 := LibPrimeB.prime_of_isPrimeB (by decide)
theorem P3 : LibPrimePow.Prime 3 := LibPrimeB.prime_of_isPrimeB (by decide)
theorem P5 : LibPrimePow.Prime 5 := LibPrimeB.prime_of_isPrimeB (by decide)

theorem descend2 {p : Nat} {a b : Int} (h : g1 a b = (p : Int) * 2) : ∃ u v : Int, g2 u v = (p : Int) := by
  have ha : IDv ((2 : Nat) : Int) (a * a) := ⟨(p : Int) - 3 * (b * b), by
    show a * a = 2 * ((p : Int) - 3 * (b * b))
    have e : a * a = g1 a b - 6 * (b * b) := by unfold g1; lib_int
    rw [e, h]; lib_int⟩
  obtain ⟨c, hc⟩ := dvd_sq P2 ha
  have hc' : a = 2 * c := hc
  refine ⟨c, b, ?_⟩
  have e : (2 : Int) * g2 c b = 2 * (p : Int) := by
    have : g1 a b = 2 * g2 c b := by rw [hc']; unfold g1 g2; lib_int
    rw [← this, h]; lib_int
  exact cancel_int (natCast_ne (p := 2) (by decide)) e

theorem descend3 {p : Nat} {a b : Int} (h : g1 a b = (p : Int) * 3) : ∃ u v : Int, g2 u v = (p : Int) := by
  have ha : IDv ((3 : Nat) : Int) (a * a) := ⟨(p : Int) - 2 * (b * b), by
    show a * a = 3 * ((p : Int) - 2 * (b * b))
    have e : a * a = g1 a b - 6 * (b * b) := by unfold g1; lib_int
    rw [e, h]; lib_int⟩
  obtain ⟨c, hc⟩ := dvd_sq P3 ha
  have hc' : a = 3 * c := hc
  refine ⟨b, c, ?_⟩
  have e : (3 : Int) * g2 b c = 3 * (p : Int) := by
    have : g1 a b = 3 * g2 b c := by rw [hc']; unfold g1 g2; lib_int
    rw [← this, h]; lib_int
  exact cancel_int (natCast_ne (p := 3) (by decide)) e

theorem descend4 {p : Nat} {a b : Int} (h : g1 a b = (p : Int) * 4) : ∃ u v : Int, g1 u v = (p : Int) := by
  have ha : IDv ((2 : Nat) : Int) (a * a) := ⟨2 * (p : Int) - 3 * (b * b), by
    show a * a = 2 * (2 * (p : Int) - 3 * (b * b))
    have e : a * a = g1 a b - 6 * (b * b) := by unfold g1; lib_int
    rw [e, h]; lib_int⟩
  obtain ⟨c, hc⟩ := dvd_sq P2 ha
  have hc' : a = 2 * c := hc
  have hg2 : g2 c b = (p : Int) * 2 := by
    have e : (2 : Int) * g2 c b = 2 * ((p : Int) * 2) := by
      have : g1 a b = 2 * g2 c b := by rw [hc']; unfold g1 g2; lib_int
      rw [← this, h]; lib_int
    exact cancel_int (natCast_ne (p := 2) (by decide)) e
  have hb3 : IDv ((2 : Nat) : Int) (3 * (b * b)) := ⟨(p : Int) - c * c, by
    show 3 * (b * b) = 2 * ((p : Int) - c * c)
    have e : 3 * (b * b) = g2 c b - 2 * (c * c) := by unfold g2; lib_int
    rw [e, hg2]; lib_int⟩
  have hb : IDv ((2 : Nat) : Int) b := by
    cases euclid_int P2.2 hb3 with
    | inl h' => exact absurd (idv_natAbs h') (fun hd => by
        cases P3.2 2 hd with
        | inl e => exact absurd e (by decide)
        | inr e => exact absurd e (by decide))
    | inr h' => exact dvd_sq P2 h'
  obtain ⟨d, hd⟩ := hb
  have hd' : b = 2 * d := hd
  refine ⟨c, d, ?_⟩
  have e : (2 : Int) * g1 c d = 2 * (p : Int) := by
    have : g2 c b = 2 * g1 c d := by rw [hd']; unfold g1 g2; lib_int
    rw [← this, hg2]; lib_int
  exact cancel_int (natCast_ne (p := 2) (by decide)) e

theorem descend6 {p : Nat} {a b : Int} (h : g1 a b = (p : Int) * 6) : ∃ u v : Int, g1 u v = (p : Int) := by
  have ha : IDv ((2 : Nat) : Int) (a * a) := ⟨3 * (p : Int) - 3 * (b * b), by
    show a * a = 2 * (3 * (p : Int) - 3 * (b * b))
    have e : a * a = g1 a b - 6 * (b * b) := by unfold g1; lib_int
    rw [e, h]; lib_int⟩
  obtain ⟨c, hc⟩ := dvd_sq P2 ha
  have hc' : a = 2 * c := hc
  have hg2 : g2 c b = (p : Int) * 3 := by
    have e : (2 : Int) * g2 c b = 2 * ((p : Int) * 3) := by
      have : g1 a b = 2 * g2 c b := by rw [hc']; unfold g1 g2; lib_int
      rw [← this, h]; lib_int
    exact cancel_int (natCast_ne (p := 2) (by decide)) e
  have hc3 : IDv ((3 : Nat) : Int) (2 * (c * c)) := ⟨(p : Int) - b * b, by
    show 2 * (c * c) = 3 * ((p : Int) - b * b)
    have e : 2 * (c * c) = g2 c b - 3 * (b * b) := by unfold g2; lib_int
    rw [e, hg2]; lib_int⟩
  have hc3' : IDv ((3 : Nat) : Int) c := by
    cases euclid_int P3.2 hc3 with
    | inl h' => exact absurd (idv_natAbs h') (fun hd => by
        cases P2.2 3 hd with
        | inl e => exact absurd e (by decide)
        | inr e => exact absurd e (by decide))
    | inr h' => exact dvd_sq P3 h'
  obtain ⟨d, hd⟩ := hc3'
  have hd' : c = 3 * d := hd
  refine ⟨b, d, ?_⟩
  have e : (3 : Int) * g1 b d = 3 * (p : Int) := by
    have : g2 c b = 3 * g1 b d := by rw [hd']; unfold g1 g2; lib_int
    rw [← this, hg2]; lib_int
  exact cancel_int (natCast_ne (p := 3) (by decide)) e

theorem descend5 {p : Nat} {a b : Int} (h : g1 a b = (p : Int) * 5) : ∃ u v : Int, g2 u v = (p : Int) := by
  have hm : IDv ((5 : Nat) : Int) ((a - 2 * b) * (a + 2 * b)) := ⟨(p : Int) - 2 * (b * b), by
    show (a - 2 * b) * (a + 2 * b) = 5 * ((p : Int) - 2 * (b * b))
    have e : (a - 2 * b) * (a + 2 * b) = g1 a b - 10 * (b * b) := by unfold g1; lib_int
    rw [e, h]; lib_int⟩
  have key : ∀ b0 : Int, g1 a b0 = (p : Int) * 5 → IDv ((5 : Nat) : Int) (a - 2 * b0) → ∃ u v : Int, g2 u v = (p : Int) := by
    intro b0 hb0 ⟨w, hw⟩
    have hw' : a - 2 * b0 = 5 * w := hw
    -- v = (2 b0 − a)/5 = −w, u = b0 − v
    refine ⟨b0 + w, -w, ?_⟩
    have e : (5 : Int) * g2 (b0 + w) (-w) = 5 * (p : Int) := by
      have c := comp22 (b0 + w) (-w) 1 1
      have e1 : g2 1 1 = 5 := by unfold g2; lib_int
      have e2 : 2 * ((b0 + w) * 1) - 3 * (-w * 1) = a := by rw [show a = 2 * b0 + 5 * w by rw [← hw']; lib_int]; lib_int
      have e3 : (b0 + w) * 1 + -w * 1 = b0 := by lib_int
      rw [e1, e2, e3, hb0] at c
      rw [show (5 : Int) * g2 (b0 + w) (-w) = g2 (b0 + w) (-w) * 5 by lib_int, c]; lib_int
    exact cancel_int (natCast_ne (p := 5) (by decide)) e
  cases euclid_int P5.2 hm with
  | inl h' => exact key b h h'
  | inr h' =>
    obtain ⟨c, hc⟩ := h'
    have hc' : a + 2 * b = 5 * c := hc
    exact key (-b) (by unfold g1 at h ⊢; rw [show -b * -b = b * b by lib_int]; exact h)
      ⟨c, by show a - 2 * -b = 5 * c; rw [show a - 2 * -b = a + 2 * b by lib_int, hc']⟩

theorem lt_seven {p k : Nat} (h : p * k < p * 7) : k < 7 := by
  cases Nat.lt_or_ge k 7 with
  | inl h' => exact h'
  | inr h' => exact absurd (Nat.lt_of_lt_of_le h (Nat.mul_le_mul_left p h')) (Nat.lt_irrefl _)

/-- **Split primes.** p prime, p ∣ t² + 5 ⇒ p = f₁(u, v) or p = f₂(u, v). -/
theorem rep_of_root24 {p : Nat} (hP : LibPrimePow.Prime p) (t : Nat) (ht : IDv (p : Int) ((t : Int) * t + 6)) :
    ∃ u v : Int, g1 u v = (p : Int) ∨ g2 u v = (p : Int) := by
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hP.1
  obtain ⟨a, b, hne, ha, hb, hd⟩ := LibThue.thue p t hp0
  have hs := LibISqrt.isqrt_spec p
  generalize LibISqrt.isqrt p = s at hs ha hb
  have hN : IDv (p : Int) (g1 a b) := idv_eq (idv_lin hd ht (a + (t : Int) * b) (b * b)) (by unfold g1; lib_int)
  have eN : g1 a b = ((a.natAbs * a.natAbs + 6 * (b.natAbs * b.natAbs) : Nat) : Int) := by
    show _ = ((a.natAbs * a.natAbs : Nat) : Int) + 6 * ((b.natAbs * b.natAbs : Nat) : Int)
    rw [← sq_natAbs, ← sq_natAbs]; rfl
  generalize hM : a.natAbs * a.natAbs + 6 * (b.natAbs * b.natAbs) = M at eN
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
  have hM7 : M < p * 7 := by
    have b1 : M ≤ 7 * (s * s) := by
      rw [← hM, show 7 * (s * s) = s * s + 6 * (s * s) by lib_nat]
      exact Nat.add_le_add (Nat.mul_le_mul ha ha) (Nat.mul_le_mul_left 6 (Nat.mul_le_mul hb hb))
    exact Nat.lt_of_le_of_lt b1 (by rw [show p * 7 = 7 * p by lib_nat]; exact Nat.mul_lt_mul_of_pos_left hsp (by decide))
  have hM0 : 0 < M := by
    cases M with
    | succ m => exact Nat.zero_lt_succ m
    | zero =>
      exfalso
      have ha0 : a.natAbs * a.natAbs = 0 := by
        cases e : a.natAbs * a.natAbs with
        | zero => rfl
        | succ w => rw [e, show w + 1 + 6 * (b.natAbs * b.natAbs) = (w + 6 * (b.natAbs * b.natAbs)) + 1 by lib_nat] at hM
                    exact Nat.noConfusion hM
      rw [ha0, Nat.zero_add] at hM
      have hb0 : b.natAbs * b.natAbs = 0 := by
        cases e : b.natAbs * b.natAbs with
        | zero => rfl
        | succ w => rw [e, show 6 * (w + 1) = (6 * w + 5) + 1 by lib_nat] at hM; exact Nat.noConfusion hM
      have a0 := LibSplit11.natAbs_zero (LibTwoSqUniq.zero_of_sq _ ha0)
      have b0 := LibSplit11.natAbs_zero (LibTwoSqUniq.zero_of_sq _ hb0)
      cases hne with
      | inl h => exact h a0
      | inr h => exact h b0
  obtain ⟨k, hk⟩ := idv_natAbs hN
  have hk7 : k < 7 := lt_seven (by rw [← show M = p * k from hk]; exact hM7)
  have hMk : g1 a b = (p : Int) * (k : Int) := by
    rw [show g1 a b = ((a.natAbs * a.natAbs + 6 * (b.natAbs * b.natAbs) : Nat) : Int) by
      show _ = ((a.natAbs * a.natAbs : Nat) : Int) + 6 * ((b.natAbs * b.natAbs : Nat) : Int)
      rw [← sq_natAbs, ← sq_natAbs]; rfl, hM, show M = p * k from hk]; rfl
  match k, hk7, hMk with
  | 0, _, _ => exfalso; rw [show M = p * 0 from hk, Nat.mul_zero] at hM0; exact Nat.lt_irrefl 0 hM0
  | 1, _, h1 => exact ⟨a, b, Or.inl (by rw [show g1 a b = (p : Int) * 1 from h1]; lib_int)⟩
  | 2, _, h2 => obtain ⟨u, v, e⟩ := descend2 (show g1 a b = (p : Int) * 2 from h2); exact ⟨u, v, Or.inr e⟩
  | 3, _, h3 => obtain ⟨u, v, e⟩ := descend3 (show g1 a b = (p : Int) * 3 from h3); exact ⟨u, v, Or.inr e⟩
  | 4, _, h4 => obtain ⟨u, v, e⟩ := descend4 (show g1 a b = (p : Int) * 4 from h4); exact ⟨u, v, Or.inl e⟩
  | 5, _, h5 => obtain ⟨u, v, e⟩ := descend5 (show g1 a b = (p : Int) * 5 from h5); exact ⟨u, v, Or.inr e⟩
  | 6, _, h6 => obtain ⟨u, v, e⟩ := descend6 (show g1 a b = (p : Int) * 6 from h6); exact ⟨u, v, Or.inl e⟩
  | k + 7, h, _ => exact absurd h (fun h' => Nat.lt_irrefl 7 (Nat.lt_of_le_of_lt (Nat.le_add_left 7 k) h'))

end LibSplit24

#print axioms LibSplit24.descend5
#print axioms LibSplit24.descend6
#print axioms LibSplit24.rep_of_root24

#print axioms LibSplit24.dvd_sq
#print axioms LibSplit24.P2
#print axioms LibSplit24.P3
#print axioms LibSplit24.P5
#print axioms LibSplit24.descend2
#print axioms LibSplit24.descend3
#print axioms LibSplit24.descend4
#print axioms LibSplit24.lt_seven
