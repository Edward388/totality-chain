/-
  lib/Split40.lean — T46 shared library (G1559c, discriminant −40): primes p, 3 ∤ p, dividing t² + 10 are represented by
  g₁ = x² + 10y² = gd1 5 or by g₂ = 2x² + 5y² = gd2 5.

    three_sq        3 ∣ x² + y² ⇒ 3 ∣ x, 3 ∣ y
    descend2..10    g₁(a, b) = kp ⇒ p = g₂ (k = 2, 5, 7, 8) or g₁ (k = 4, 9, 10);  k = 3, 6 force 3 ∣ p
                    (k = 7: comp22 with g₂(1, 1) = 7)
    rep_of_root40   p prime, 3 ∤ p, p ∣ t² + 10 ⇒ p = g₁(u, v) or p = g₂(u, v)     (Thue: g₁(a, b) = kp, k ≤ 10)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Comp40
import lib.Split24

namespace LibSplit40
open LibMod LibGcd LibIntBox LibNormPiA LibNormPiC LibChi11 LibPairDiag

theorem dvd_sq {q : Nat} (hq : LibPrimePow.Prime q) {a : Int} (h : IDv (q : Int) (a * a)) : IDv (q : Int) a :=
  (euclid_int hq.2 h).elim id id

theorem P2 : LibPrimePow.Prime 2 := LibPrimeB.prime_of_isPrimeB (by decide)
theorem P3 : LibPrimePow.Prime 3 := LibPrimeB.prime_of_isPrimeB (by decide)
theorem P5 : LibPrimePow.Prime 5 := LibPrimeB.prime_of_isPrimeB (by decide)
theorem P7 : LibPrimePow.Prime 7 := LibPrimeB.prime_of_isPrimeB (by decide)

theorem n2_5 : ¬ 2 ∣ (5 : Int).natAbs := fun hd => by
  cases P5.2 2 hd with
  | inl e => exact absurd e (by decide)
  | inr e => exact absurd e (by decide)
theorem n5_2 : ¬ 5 ∣ (2 : Int).natAbs := fun hd => by
  cases P2.2 5 hd with
  | inl e => exact absurd e (by decide)
  | inr e => exact absurd e (by decide)

theorem res3 (x : Int) : ∃ r : Nat, ∃ A : Int, r < 3 ∧ x = (r : Int) + 3 * A := by
  obtain ⟨xn, c, hc⟩ := res_nat (P := 3) (by decide) x
  have s := spec 3 xn
  have hr := md_lt (n := 3) (by decide) xn
  refine ⟨md 3 xn, (dv 3 xn : Int) - c, hr, ?_⟩
  have e : (xn : Int) = 3 * (dv 3 xn : Int) + (md 3 xn : Int) := congrArg (fun n : Nat => (n : Int)) s
  have hc' : (xn : Int) - x = 3 * c := hc
  have hx : x = (xn : Int) - 3 * c := by rw [← hc']; lib_int
  rw [hx, e]; lib_int

def chk3 : Bool := allB 3 (fun r => allB 3 (fun s => !(Nat.beq (md 3 (r * r + s * s)) 0) || (Nat.beq r 0 && Nat.beq s 0)))
theorem chk3_true : chk3 = true := by decide

theorem three_sq {x y : Int} (h : IDv ((3 : Nat) : Int) (x * x + y * y)) : IDv ((3 : Nat) : Int) x ∧ IDv ((3 : Nat) : Int) y := by
  obtain ⟨r, A, hr, hx⟩ := res3 x
  obtain ⟨s, B, hs, hy⟩ := res3 y
  have hd : IDv ((3 : Nat) : Int) ((r * r + s * s : Nat) : Int) :=
    idv_eq (idv_lin h (idv_self ((3 : Nat) : Int)) 1 (-(2 * ((r : Int) * A) + 3 * (A * A) + 2 * ((s : Int) * B) + 3 * (B * B))))
      (by rw [hx, hy, LibTwoSqJacobi.cast_add, LibGenus20.cast_mul', LibGenus20.cast_mul', LibGenus20.c3]; lib_int)
  have h0 : md 3 (r * r + s * s) = 0 := md_zero_of_dvd (by decide) (idv_natAbs hd)
  have t := allB_spec _ _ (allB_spec _ _ chk3_true r hr) s hs
  have t' : (Nat.beq r 0 && Nat.beq s 0) = true := by
    have t2 : (!(Nat.beq (md 3 (r * r + s * s)) 0) || (Nat.beq r 0 && Nat.beq s 0)) = true := t
    rw [h0] at t2; exact t2
  obtain ⟨e1, e2⟩ := LibTwoSqPiQ.and_split t'
  have r0 := Nat.eq_of_beq_eq_true e1
  have s0 := Nat.eq_of_beq_eq_true e2
  refine ⟨⟨A, ?_⟩, ⟨B, ?_⟩⟩
  · rw [hx, r0]; show (0 : Int) + 3 * A = 3 * A; lib_int
  · rw [hy, s0]; show (0 : Int) + 3 * B = 3 * B; lib_int

theorem three_g1 {a b : Int} (h : IDv ((3 : Nat) : Int) (gd1 5 a b)) : IDv ((3 : Nat) : Int) a ∧ IDv ((3 : Nat) : Int) b :=
  three_sq (idv_eq (idv_lin h (idv_self ((3 : Nat) : Int)) 1 (-(3 * (b * b)))) (by unfold gd1; rw [LibGenus20.c3]; lib_int))

theorem g1_dvd3 {p : Nat} {a b : Int} (h : gd1 5 a b = (p : Int) * 3) (h3 : ¬ 3 ∣ p) : IDv ((3 : Nat) : Int) a →
    IDv ((3 : Nat) : Int) b → False := fun ⟨c, hc⟩ ⟨d, hd⟩ => by
  have e : (3 : Int) * (3 * gd1 5 c d) = 3 * (p : Int) := by
    rw [show (3 : Int) * (3 * gd1 5 c d) = gd1 5 a b by rw [hc, hd, LibGenus20.c3]; unfold gd1; lib_int, h]; lib_int
  have e2 := cancel_int (natCast_ne (p := 3) (by decide)) e
  exact h3 (idv_natAbs (⟨gd1 5 c d, e2.symm⟩ : IDv ((3 : Nat) : Int) (p : Int)))

theorem descend2 {p : Nat} {a b : Int} (h : gd1 5 a b = (p : Int) * 2) : ∃ u v : Int, gd2 5 u v = (p : Int) := by
  have ha : IDv ((2 : Nat) : Int) (a * a) := ⟨(p : Int) - 5 * (b * b), by
    show a * a = 2 * ((p : Int) - 5 * (b * b))
    have e : a * a = gd1 5 a b - 10 * (b * b) := by unfold gd1; lib_int
    rw [e, h]; lib_int⟩
  obtain ⟨c, hc⟩ := dvd_sq P2 ha
  have hc' : a = 2 * c := hc
  refine ⟨c, b, ?_⟩
  have e : (2 : Int) * gd2 5 c b = 2 * (p : Int) := by
    have : gd1 5 a b = 2 * gd2 5 c b := by rw [hc']; unfold gd1 gd2; lib_int
    rw [← this, h]; lib_int
  exact cancel_int (natCast_ne (p := 2) (by decide)) e

/-- g₂(c, b) = 2m ⇒ 2 ∣ b -/
theorem two_b {c b m : Int} (h : gd2 5 c b = 2 * m) : ∃ d, b = 2 * d := by
  have hb5 : IDv ((2 : Nat) : Int) (5 * (b * b)) := ⟨m - c * c, by
    show 5 * (b * b) = 2 * (m - c * c)
    have e : 5 * (b * b) = gd2 5 c b - 2 * (c * c) := by unfold gd2; lib_int
    rw [e, h]; lib_int⟩
  cases euclid_int P2.2 hb5 with
  | inl h' => exact absurd (idv_natAbs h') n2_5
  | inr h' => exact dvd_sq P2 h'

theorem descend4 {p : Nat} {a b : Int} (h : gd1 5 a b = (p : Int) * 4) : ∃ u v : Int, gd1 5 u v = (p : Int) := by
  have ha : IDv ((2 : Nat) : Int) (a * a) := ⟨2 * (p : Int) - 5 * (b * b), by
    show a * a = 2 * (2 * (p : Int) - 5 * (b * b))
    have e : a * a = gd1 5 a b - 10 * (b * b) := by unfold gd1; lib_int
    rw [e, h]; lib_int⟩
  obtain ⟨c, hc⟩ := dvd_sq P2 ha
  have hc' : a = 2 * c := hc
  have hg2 : gd2 5 c b = 2 * (p : Int) := by
    have e : (2 : Int) * gd2 5 c b = 2 * (2 * (p : Int)) := by
      have : gd1 5 a b = 2 * gd2 5 c b := by rw [hc']; unfold gd1 gd2; lib_int
      rw [← this, h]; lib_int
    exact cancel_int (natCast_ne (p := 2) (by decide)) e
  obtain ⟨d, hd⟩ := two_b hg2
  refine ⟨c, d, ?_⟩
  have e : (2 : Int) * gd1 5 c d = 2 * (p : Int) := by
    have : gd2 5 c b = 2 * gd1 5 c d := by rw [hd]; unfold gd1 gd2; lib_int
    rw [← this, hg2]
  exact cancel_int (natCast_ne (p := 2) (by decide)) e

theorem descend8 {p : Nat} {a b : Int} (h : gd1 5 a b = (p : Int) * 8) : ∃ u v : Int, gd2 5 u v = (p : Int) := by
  have h4 : gd1 5 a b = ((p * 2 : Nat) : Int) * 4 := by rw [h]; show _ = (p : Int) * 2 * 4; lib_int
  obtain ⟨u, v, e⟩ := descend4 h4
  exact descend2 (show gd1 5 u v = (p : Int) * 2 from e)

theorem descend5 {p : Nat} {a b : Int} (h : gd1 5 a b = (p : Int) * 5) : ∃ u v : Int, gd2 5 u v = (p : Int) := by
  have ha : IDv ((5 : Nat) : Int) (a * a) := ⟨(p : Int) - 2 * (b * b), by
    show a * a = 5 * ((p : Int) - 2 * (b * b))
    have e : a * a = gd1 5 a b - 10 * (b * b) := by unfold gd1; lib_int
    rw [e, h]; lib_int⟩
  obtain ⟨c, hc⟩ := dvd_sq P5 ha
  have hc' : a = 5 * c := hc
  refine ⟨b, c, ?_⟩
  have e : (5 : Int) * gd2 5 b c = 5 * (p : Int) := by
    have : gd1 5 a b = 5 * gd2 5 b c := by rw [hc']; unfold gd1 gd2; lib_int
    rw [← this, h]; lib_int
  exact cancel_int (natCast_ne (p := 5) (by decide)) e

theorem descend10 {p : Nat} {a b : Int} (h : gd1 5 a b = (p : Int) * 10) : ∃ u v : Int, gd1 5 u v = (p : Int) := by
  have ha : IDv ((2 : Nat) : Int) (a * a) := ⟨5 * ((p : Int) - b * b), by
    show a * a = 2 * (5 * ((p : Int) - b * b))
    have e : a * a = gd1 5 a b - 10 * (b * b) := by unfold gd1; lib_int
    rw [e, h]; lib_int⟩
  obtain ⟨c, hc⟩ := dvd_sq P2 ha
  have hc' : a = 2 * c := hc
  have hc5 : IDv ((5 : Nat) : Int) (2 * (c * c)) := ⟨(p : Int) - b * b, by
    show 2 * (c * c) = 5 * ((p : Int) - b * b)
    have e : (2 : Int) * (2 * (c * c)) = 2 * (5 * ((p : Int) - b * b)) := by
      rw [show (2 : Int) * (2 * (c * c)) = gd1 5 a b - 10 * (b * b) by rw [hc']; unfold gd1; lib_int, h]; lib_int
    exact cancel_int (natCast_ne (p := 2) (by decide)) e⟩
  have hc5' : IDv ((5 : Nat) : Int) c := by
    cases euclid_int P5.2 hc5 with
    | inl h' => exact absurd (idv_natAbs h') n5_2
    | inr h' => exact dvd_sq P5 h'
  obtain ⟨e, he⟩ := hc5'
  have he' : c = 5 * e := he
  refine ⟨b, e, ?_⟩
  have eq : (10 : Int) * gd1 5 b e = 10 * (p : Int) := by
    rw [show (10 : Int) * gd1 5 b e = gd1 5 a b by rw [hc', he']; unfold gd1; lib_int, h]; lib_int
  exact cancel_int (natCast_ne (p := 10) (by decide)) eq

theorem descend9 {p : Nat} {a b : Int} (h : gd1 5 a b = (p : Int) * 9) : ∃ u v : Int, gd1 5 u v = (p : Int) := by
  have h3 : IDv ((3 : Nat) : Int) (gd1 5 a b) := ⟨(p : Int) * 3, by rw [h, LibGenus20.c3]; lib_int⟩
  obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := three_g1 h3
  refine ⟨c, d, ?_⟩
  have e : (9 : Int) * gd1 5 c d = 9 * (p : Int) := by
    rw [show (9 : Int) * gd1 5 c d = gd1 5 a b by rw [hc, hd, LibGenus20.c3]; unfold gd1; lib_int, h]; lib_int
  exact cancel_int (natCast_ne (p := 9) (by decide)) e

theorem descend3 {p : Nat} {a b : Int} (h : gd1 5 a b = (p : Int) * 3) (h3 : ¬ 3 ∣ p) : False := by
  have hd : IDv ((3 : Nat) : Int) (gd1 5 a b) := ⟨(p : Int), by rw [h, LibGenus20.c3]; lib_int⟩
  obtain ⟨ha, hb⟩ := three_g1 hd
  exact g1_dvd3 h h3 ha hb

theorem descend6 {p : Nat} {a b : Int} (h : gd1 5 a b = (p : Int) * 6) (h3 : ¬ 3 ∣ p) : False := by
  have ha : IDv ((2 : Nat) : Int) (a * a) := ⟨3 * (p : Int) - 5 * (b * b), by
    show a * a = 2 * (3 * (p : Int) - 5 * (b * b))
    have e : a * a = gd1 5 a b - 10 * (b * b) := by unfold gd1; lib_int
    rw [e, h]; lib_int⟩
  obtain ⟨c, hc⟩ := dvd_sq P2 ha
  have hc' : a = 2 * c := hc
  have hg2 : gd2 5 c b = (p : Int) * 3 := by
    have e : (2 : Int) * gd2 5 c b = 2 * ((p : Int) * 3) := by
      have : gd1 5 a b = 2 * gd2 5 c b := by rw [hc']; unfold gd1 gd2; lib_int
      rw [← this, h]; lib_int
    exact cancel_int (natCast_ne (p := 2) (by decide)) e
  -- 2c² + 5b² = 3p ⇒ 3 ∣ c² + b²
  have hcb2 : IDv ((3 : Nat) : Int) (2 * (c * c + b * b)) := ⟨(p : Int) - b * b, by
    have e : 2 * (c * c + b * b) = gd2 5 c b - 3 * (b * b) := by unfold gd2; lib_int
    rw [e, hg2, LibGenus20.c3]; lib_int⟩
  have hcb : IDv ((3 : Nat) : Int) (c * c + b * b) := by
    cases euclid_int P3.2 hcb2 with
    | inl h' => exact absurd (idv_natAbs h') (fun hd => by
        cases P2.2 3 hd with
        | inl e => exact absurd e (by decide)
        | inr e => exact absurd e (by decide))
    | inr h' => exact h'
  obtain ⟨⟨e, he⟩, ⟨f, hf⟩⟩ := three_sq hcb
  have eq : (3 : Int) * (3 * gd2 5 e f) = 3 * (p : Int) := by
    rw [show (3 : Int) * (3 * gd2 5 e f) = gd2 5 c b by rw [he, hf, LibGenus20.c3]; unfold gd2; lib_int, hg2]; lib_int
  have e2 := cancel_int (natCast_ne (p := 3) (by decide)) eq
  exact h3 (idv_natAbs (⟨gd2 5 e f, e2.symm⟩ : IDv ((3 : Nat) : Int) (p : Int)))

theorem descend7 {p : Nat} {a b : Int} (h : gd1 5 a b = (p : Int) * 7) : ∃ u v : Int, gd2 5 u v = (p : Int) := by
  have hm : IDv ((7 : Nat) : Int) ((a - 2 * b) * (a + 2 * b)) := ⟨(p : Int) - 2 * (b * b), by
    show (a - 2 * b) * (a + 2 * b) = 7 * ((p : Int) - 2 * (b * b))
    have e : (a - 2 * b) * (a + 2 * b) = gd1 5 a b - 14 * (b * b) := by unfold gd1; lib_int
    rw [e, h]; lib_int⟩
  have key : ∀ b0 : Int, gd1 5 a b0 = (p : Int) * 7 → IDv ((7 : Nat) : Int) (a - 2 * b0) → ∃ u v : Int, gd2 5 u v = (p : Int) := by
    intro b0 hb0 ⟨w, hw⟩
    have hw' : a - 2 * b0 = 7 * w := hw
    refine ⟨b0 + w, -w, ?_⟩
    have e : (7 : Int) * gd2 5 (b0 + w) (-w) = 7 * (p : Int) := by
      have c : gd2 5 (b0 + w) (-w) * 7 = gd1 5 a b0 := by
        rw [show a = 2 * b0 + 7 * w by rw [← hw']; lib_int]; unfold gd1 gd2; lib_int
      rw [show (7 : Int) * gd2 5 (b0 + w) (-w) = gd2 5 (b0 + w) (-w) * 7 by lib_int, c, hb0]; lib_int
    exact cancel_int (natCast_ne (p := 7) (by decide)) e
  cases euclid_int P7.2 hm with
  | inl h' => exact key b h h'
  | inr h' =>
    obtain ⟨c, hc⟩ := h'
    have hc' : a + 2 * b = 7 * c := hc
    exact key (-b) (by unfold gd1 at h ⊢; rw [show -b * -b = b * b by lib_int]; exact h)
      ⟨c, by show a - 2 * -b = 7 * c; rw [show a - 2 * -b = a + 2 * b by lib_int, hc']⟩

theorem lt_eleven {p k : Nat} (h : p * k < p * 11) : k < 11 := by
  cases Nat.lt_or_ge k 11 with
  | inl h' => exact h'
  | inr h' => exact absurd (Nat.lt_of_lt_of_le h (Nat.mul_le_mul_left p h')) (Nat.lt_irrefl _)

/-- **Split primes.** p prime, 3 ∤ p, p ∣ t² + 10 ⇒ p = g₁(u, v) or p = g₂(u, v). -/
theorem rep_of_root40 {p : Nat} (hP : LibPrimePow.Prime p) (h3 : ¬ 3 ∣ p) (t : Nat) (ht : IDv (p : Int) ((t : Int) * t + 10)) :
    ∃ u v : Int, gd1 5 u v = (p : Int) ∨ gd2 5 u v = (p : Int) := by
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hP.1
  obtain ⟨a, b, hne, ha, hb, hd⟩ := LibThue.thue p t hp0
  have hs := LibISqrt.isqrt_spec p
  generalize LibISqrt.isqrt p = s at hs ha hb
  have hN : IDv (p : Int) (gd1 5 a b) := idv_eq (idv_lin hd ht (a + (t : Int) * b) (b * b)) (by unfold gd1; lib_int)
  have eN : gd1 5 a b = ((a.natAbs * a.natAbs + 10 * (b.natAbs * b.natAbs) : Nat) : Int) := by
    show _ = ((a.natAbs * a.natAbs : Nat) : Int) + 10 * ((b.natAbs * b.natAbs : Nat) : Int)
    rw [← sq_natAbs, ← sq_natAbs]; unfold gd1; lib_int
  generalize hM : a.natAbs * a.natAbs + 10 * (b.natAbs * b.natAbs) = M at eN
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
  have hM11 : M < p * 11 := by
    have b1 : M ≤ 11 * (s * s) := by
      rw [← hM, show 11 * (s * s) = s * s + 10 * (s * s) by lib_nat]
      exact Nat.add_le_add (Nat.mul_le_mul ha ha) (Nat.mul_le_mul_left 10 (Nat.mul_le_mul hb hb))
    exact Nat.lt_of_le_of_lt b1 (by rw [show p * 11 = 11 * p by lib_nat]; exact Nat.mul_lt_mul_of_pos_left hsp (by decide))
  have hM0 : 0 < M := by
    cases M with
    | succ m => exact Nat.zero_lt_succ m
    | zero =>
      exfalso
      have ha0 : a.natAbs * a.natAbs = 0 := by
        cases e : a.natAbs * a.natAbs with
        | zero => rfl
        | succ w => rw [e, show w + 1 + 10 * (b.natAbs * b.natAbs) = (w + 10 * (b.natAbs * b.natAbs)) + 1 by lib_nat] at hM
                    exact Nat.noConfusion hM
      rw [ha0, Nat.zero_add] at hM
      have hb0 : b.natAbs * b.natAbs = 0 := by
        cases e : b.natAbs * b.natAbs with
        | zero => rfl
        | succ w => rw [e, show 10 * (w + 1) = (10 * w + 9) + 1 by lib_nat] at hM; exact Nat.noConfusion hM
      have a0 := LibSplit11.natAbs_zero (LibTwoSqUniq.zero_of_sq _ ha0)
      have b0 := LibSplit11.natAbs_zero (LibTwoSqUniq.zero_of_sq _ hb0)
      cases hne with
      | inl h => exact h a0
      | inr h => exact h b0
  obtain ⟨k, hk⟩ := idv_natAbs hN
  have hk11 : k < 11 := lt_eleven (by rw [← show M = p * k from hk]; exact hM11)
  have hMk : gd1 5 a b = (p : Int) * (k : Int) := by
    rw [eN, show M = p * k from hk]; rfl
  match k, hk11, hMk with
  | 0, _, _ => exfalso; rw [show M = p * 0 from hk, Nat.mul_zero] at hM0; exact Nat.lt_irrefl 0 hM0
  | 1, _, h1 => exact ⟨a, b, Or.inl (by rw [show gd1 5 a b = (p : Int) * 1 from h1]; lib_int)⟩
  | 2, _, h2 => obtain ⟨u, v, e⟩ := descend2 (show gd1 5 a b = (p : Int) * 2 from h2); exact ⟨u, v, Or.inr e⟩
  | 3, _, h' => exact absurd (descend3 (show gd1 5 a b = (p : Int) * 3 from h') h3) id
  | 4, _, h4 => obtain ⟨u, v, e⟩ := descend4 (show gd1 5 a b = (p : Int) * 4 from h4); exact ⟨u, v, Or.inl e⟩
  | 5, _, h5 => obtain ⟨u, v, e⟩ := descend5 (show gd1 5 a b = (p : Int) * 5 from h5); exact ⟨u, v, Or.inr e⟩
  | 6, _, h' => exact absurd (descend6 (show gd1 5 a b = (p : Int) * 6 from h') h3) id
  | 7, _, h7 => obtain ⟨u, v, e⟩ := descend7 (show gd1 5 a b = (p : Int) * 7 from h7); exact ⟨u, v, Or.inr e⟩
  | 8, _, h8 => obtain ⟨u, v, e⟩ := descend8 (show gd1 5 a b = (p : Int) * 8 from h8); exact ⟨u, v, Or.inr e⟩
  | 9, _, h9 => obtain ⟨u, v, e⟩ := descend9 (show gd1 5 a b = (p : Int) * 9 from h9); exact ⟨u, v, Or.inl e⟩
  | 10, _, h10 => obtain ⟨u, v, e⟩ := descend10 (show gd1 5 a b = (p : Int) * 10 from h10); exact ⟨u, v, Or.inl e⟩
  | k + 11, h, _ => exact absurd h (fun h' => Nat.lt_irrefl 11 (Nat.lt_of_le_of_lt (Nat.le_add_left 11 k) h'))

end LibSplit40

#print axioms LibSplit40.three_sq
#print axioms LibSplit40.descend6
#print axioms LibSplit40.descend7
#print axioms LibSplit40.descend10
#print axioms LibSplit40.rep_of_root40

#print axioms LibSplit40.dvd_sq
#print axioms LibSplit40.P2
#print axioms LibSplit40.P3
#print axioms LibSplit40.P5
#print axioms LibSplit40.P7
#print axioms LibSplit40.n2_5
#print axioms LibSplit40.n5_2
#print axioms LibSplit40.res3
#print axioms LibSplit40.chk3_true
#print axioms LibSplit40.three_g1
#print axioms LibSplit40.g1_dvd3
#print axioms LibSplit40.descend2
#print axioms LibSplit40.two_b
#print axioms LibSplit40.descend4
#print axioms LibSplit40.descend8
#print axioms LibSplit40.descend5
#print axioms LibSplit40.descend9
#print axioms LibSplit40.descend3
#print axioms LibSplit40.lt_eleven
