/-
  lib/Split88.lean — T46 shared library (G1574a, discriminant −88): primes p dividing t² + 22 are represented by
  g₁ = x² + 22y² = gd1 11 or by g₂ = 2x² + 11y² = gd2 11.

    inertQ          residue table mod q ⇒ (q ∣ g₁(x, y) ⇒ q ∣ x, q ∣ y)   (q = 3, 5, 7, 17)
    contra          q inert, g₁(a, b) = p·q·k′, q ∤ k′, q ∤ p ⇒ False
    sq_down         q inert, g₁(a, b) = p·q²·k′ ⇒ g₁(c, d) = p·k′
    half1, half2    g₁(a, b) = p·2k′ ⇒ g₂(c, b) = p·k′;   g₂(c, b) = p·2j ⇒ g₁(c, d) = p·j
    d11, d22        k = 11 ⇒ p = g₂;  g₂(c, b) = 11p ⇒ p = g₁
    d13, d19        13 = g₂(1, 1), 19 = g₂(2, 1): a ≡ ±2b (13), a ≡ ±4b (19) ⇒ p = g₂
    rep_of_root88   p prime, p ∣ t² + 22 ⇒ p = g₁(u, v) or p = g₂(u, v)   (Thue: g₁(a, b) = kp, k ≤ 22)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Comp35
import lib.Split40

namespace LibSplit88
open LibMod LibGcd LibIntBox LibNormPiA LibNormPiC LibChi11 LibPairDiag

def g1N (a b : Nat) : Nat := a * a + 22 * (b * b)

def tabQ (q : Nat) : Bool := allB q (fun r => allB q (fun s => !(Nat.beq (md q (g1N r s)) 0) || (Nat.beq r 0 && Nat.beq s 0)))

set_option maxRecDepth 100000 in
theorem tab3 : tabQ 3 = true := by decide
set_option maxRecDepth 100000 in
theorem tab5 : tabQ 5 = true := by decide
set_option maxRecDepth 100000 in
theorem tab7 : tabQ 7 = true := by decide
set_option maxRecDepth 100000 in
theorem tab17 : tabQ 17 = true := by decide

theorem P3 : LibPrimePow.Prime 3 := LibPrimeB.prime_of_isPrimeB (by decide)
theorem P5 : LibPrimePow.Prime 5 := LibPrimeB.prime_of_isPrimeB (by decide)
theorem P7 : LibPrimePow.Prime 7 := LibPrimeB.prime_of_isPrimeB (by decide)
theorem P11 : LibPrimePow.Prime 11 := LibPrimeB.prime_of_isPrimeB (by decide)
theorem P13 : LibPrimePow.Prime 13 := LibPrimeB.prime_of_isPrimeB (by decide)
theorem P17 : LibPrimePow.Prime 17 := LibPrimeB.prime_of_isPrimeB (by decide)
theorem P19 : LibPrimePow.Prime 19 := LibPrimeB.prime_of_isPrimeB (by decide)

theorem cast_g1N (r s : Nat) : ((g1N r s : Nat) : Int) = gd1 11 (r : Int) (s : Int) := by
  show ((r * r : Nat) : Int) + 22 * ((s * s : Nat) : Int) = _
  unfold gd1; rw [LibGenus20.cast_mul', LibGenus20.cast_mul']; lib_int

/-- **Inert primes from a residue table.** -/
theorem inertQ (q : Nat) (hq : 0 < q) (tab : tabQ q = true) {x y : Int} (h : IDv (q : Int) (gd1 11 x y)) :
    IDv (q : Int) x ∧ IDv (q : Int) y := by
  obtain ⟨r, A, hr, hx⟩ := LibComp35.resN hq x
  obtain ⟨s, B, hs, hy⟩ := LibComp35.resN hq y
  have hd : IDv (q : Int) ((g1N r s : Nat) : Int) := by
    rw [cast_g1N]
    refine idv_eq (idv_lin h (idv_self (q : Int)) 1 (-(2 * ((r : Int) * A) + (q : Int) * (A * A) + 22 * (2 * ((s : Int) * B) + (q : Int) * (B * B))))) ?_
    rw [hx, hy]; unfold gd1; lib_int
  have h0 : md q (g1N r s) = 0 := md_zero_of_dvd hq (idv_natAbs hd)
  have t := allB_spec _ _ (allB_spec _ _ tab r hr) s hs
  have t' : (Nat.beq r 0 && Nat.beq s 0) = true := by
    have t2 : (!(Nat.beq (md q (g1N r s)) 0) || (Nat.beq r 0 && Nat.beq s 0)) = true := t
    rw [h0] at t2; exact t2
  obtain ⟨e1, e2⟩ := LibTwoSqPiQ.and_split t'
  have r0 := Nat.eq_of_beq_eq_true e1
  have s0 := Nat.eq_of_beq_eq_true e2
  refine ⟨⟨A, ?_⟩, ⟨B, ?_⟩⟩
  · rw [hx, r0]; show (0 : Int) + (q : Int) * A = (q : Int) * A; lib_int
  · rw [hy, s0]; show (0 : Int) + (q : Int) * B = (q : Int) * B; lib_int

theorem ndm {q n : Nat} (hq : 0 < q) (h : md q n ≠ 0) : ¬ q ∣ n := fun hd => h (md_zero_of_dvd hq hd)

theorem prime_eq {p q : Nat} (hP : LibPrimePow.Prime p) (hQ : LibPrimePow.Prime q) (d : q ∣ p) : p = q := by
  cases hP.2 q d with
  | inl e => exact absurd (e ▸ hQ.1) (Nat.lt_irrefl 1)
  | inr e => exact e.symm

/-- q inert, q exactly once in k ⇒ impossible. -/
theorem contra (q : Nat) (hQ : LibPrimePow.Prime q) (tab : tabQ q = true) {p : Nat} (hqp : ¬ q ∣ p)
    (kk : Nat) (hkk : ¬ q ∣ kk) {a b : Int} (h : gd1 11 a b = (p : Int) * ((q : Int) * (kk : Int))) : False := by
  have hq0 : 0 < q := Nat.lt_trans Nat.zero_lt_one hQ.1
  obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := inertQ q hq0 tab (⟨(p : Int) * (kk : Int), by rw [h]; lib_int⟩ : IDv (q : Int) (gd1 11 a b))
  have e : (q : Int) * ((q : Int) * gd1 11 c d) = (q : Int) * ((p : Int) * (kk : Int)) := by
    rw [show (q : Int) * ((q : Int) * gd1 11 c d) = gd1 11 a b by rw [hc, hd]; unfold gd1; lib_int, h]; lib_int
  have e2 := cancel_int (natCast_ne hq0) e
  cases euclid_int hQ.2 (⟨gd1 11 c d, e2.symm⟩ : IDv (q : Int) ((p : Int) * (kk : Int))) with
  | inl h' => exact hqp (idv_natAbs h')
  | inr h' => exact hkk (idv_natAbs h')

/-- q inert, q² ∣ k ⇒ divide out. -/
theorem sq_down (q : Nat) (hQ : LibPrimePow.Prime q) (tab : tabQ q = true) {p : Nat} (kk : Int) {a b : Int}
    (h : gd1 11 a b = (p : Int) * ((q : Int) * (q : Int) * kk)) : ∃ c d : Int, gd1 11 c d = (p : Int) * kk := by
  have hq0 : 0 < q := Nat.lt_trans Nat.zero_lt_one hQ.1
  obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := inertQ q hq0 tab (⟨(p : Int) * ((q : Int) * kk), by rw [h]; lib_int⟩ : IDv (q : Int) (gd1 11 a b))
  refine ⟨c, d, ?_⟩
  have e : ((q : Int) * (q : Int)) * gd1 11 c d = ((q : Int) * (q : Int)) * ((p : Int) * kk) := by
    rw [show ((q : Int) * (q : Int)) * gd1 11 c d = gd1 11 a b by rw [hc, hd]; unfold gd1; lib_int, h]; lib_int
  exact cancel_int (show (q : Int) * (q : Int) ≠ 0 from natCast_ne (p := q * q) (Nat.mul_pos hq0 hq0)) e

theorem P2 : LibPrimePow.Prime 2 := LibPrimeB.prime_of_isPrimeB (by decide)

theorem half1 {p : Nat} (kk : Int) {a b : Int} (h : gd1 11 a b = (p : Int) * (2 * kk)) : ∃ c d : Int, gd2 11 c d = (p : Int) * kk := by
  have ha : IDv ((2 : Nat) : Int) (a * a) := ⟨(p : Int) * kk - 11 * (b * b), by
    show a * a = 2 * ((p : Int) * kk - 11 * (b * b))
    have e : a * a = gd1 11 a b - 22 * (b * b) := by unfold gd1; lib_int
    rw [e, h]; lib_int⟩
  obtain ⟨c, hc⟩ := LibSplit40.dvd_sq P2 ha
  refine ⟨c, b, ?_⟩
  have e : (2 : Int) * gd2 11 c b = 2 * ((p : Int) * kk) := by
    have : gd1 11 a b = 2 * gd2 11 c b := by rw [show a = 2 * c from hc]; unfold gd1 gd2; lib_int
    rw [← this, h]; lib_int
  exact cancel_int (natCast_ne (p := 2) (by decide)) e

theorem n2_11 : ¬ 2 ∣ (11 : Int).natAbs := ndm (q := 2) (n := 11) (by decide) (by decide)

theorem half2 {p : Nat} (j : Int) {c b : Int} (h : gd2 11 c b = (p : Int) * (2 * j)) : ∃ c' d : Int, gd1 11 c' d = (p : Int) * j := by
  have hb11 : IDv ((2 : Nat) : Int) (11 * (b * b)) := ⟨(p : Int) * j - c * c, by
    show 11 * (b * b) = 2 * ((p : Int) * j - c * c)
    have e : 11 * (b * b) = gd2 11 c b - 2 * (c * c) := by unfold gd2; lib_int
    rw [e, h]; lib_int⟩
  have hb : IDv ((2 : Nat) : Int) b := by
    cases euclid_int P2.2 hb11 with
    | inl h' => exact absurd (idv_natAbs h') n2_11
    | inr h' => exact LibSplit40.dvd_sq P2 h'
  obtain ⟨d, hd⟩ := hb
  refine ⟨c, d, ?_⟩
  have e : (2 : Int) * gd1 11 c d = 2 * ((p : Int) * j) := by
    have : gd2 11 c b = 2 * gd1 11 c d := by rw [show b = 2 * d from hd]; unfold gd1 gd2; lib_int
    rw [← this, h]; lib_int
  exact cancel_int (natCast_ne (p := 2) (by decide)) e

theorem d11 {p : Nat} {a b : Int} (h : gd1 11 a b = (p : Int) * 11) : ∃ u v : Int, gd2 11 u v = (p : Int) := by
  have ha : IDv ((11 : Nat) : Int) (a * a) := ⟨(p : Int) - 2 * (b * b), by
    show a * a = 11 * ((p : Int) - 2 * (b * b))
    have e : a * a = gd1 11 a b - 22 * (b * b) := by unfold gd1; lib_int
    rw [e, h]; lib_int⟩
  obtain ⟨c, hc⟩ := LibSplit40.dvd_sq P11 ha
  refine ⟨b, c, ?_⟩
  have e : (11 : Int) * gd2 11 b c = 11 * (p : Int) := by
    have : gd1 11 a b = 11 * gd2 11 b c := by rw [show a = 11 * c from hc]; unfold gd1 gd2; lib_int
    rw [← this, h]; lib_int
  exact cancel_int (natCast_ne (p := 11) (by decide)) e

theorem n11_2 : ¬ 11 ∣ (2 : Int).natAbs := ndm (q := 11) (n := 2) (by decide) (by decide)

theorem d22 {p : Nat} {c b : Int} (h : gd2 11 c b = (p : Int) * 11) : ∃ u v : Int, gd1 11 u v = (p : Int) := by
  have hc2 : IDv ((11 : Nat) : Int) (2 * (c * c)) := ⟨(p : Int) - b * b, by
    show 2 * (c * c) = 11 * ((p : Int) - b * b)
    have e : 2 * (c * c) = gd2 11 c b - 11 * (b * b) := by unfold gd2; lib_int
    rw [e, h]; lib_int⟩
  have hc : IDv ((11 : Nat) : Int) c := by
    cases euclid_int P11.2 hc2 with
    | inl h' => exact absurd (idv_natAbs h') n11_2
    | inr h' => exact LibSplit40.dvd_sq P11 h'
  obtain ⟨e, he⟩ := hc
  refine ⟨b, e, ?_⟩
  have eq : (11 : Int) * gd1 11 b e = 11 * (p : Int) := by
    rw [show (11 : Int) * gd1 11 b e = gd2 11 c b by rw [show c = 11 * e from he]; unfold gd1 gd2; lib_int, h]; lib_int
  exact cancel_int (natCast_ne (p := 11) (by decide)) eq

theorem d13 {p : Nat} {a b : Int} (h : gd1 11 a b = (p : Int) * 13) : ∃ u v : Int, gd2 11 u v = (p : Int) := by
  have hm : IDv ((13 : Nat) : Int) ((a - 2 * b) * (a + 2 * b)) := ⟨(p : Int) - 2 * (b * b), by
    show (a - 2 * b) * (a + 2 * b) = 13 * ((p : Int) - 2 * (b * b))
    have e : (a - 2 * b) * (a + 2 * b) = gd1 11 a b - 26 * (b * b) := by unfold gd1; lib_int
    rw [e, h]; lib_int⟩
  have key : ∀ b0 : Int, gd1 11 a b0 = (p : Int) * 13 → IDv ((13 : Nat) : Int) (a - 2 * b0) → ∃ u v : Int, gd2 11 u v = (p : Int) := by
    intro b0 hb0 ⟨w, hw⟩
    have hw' : a - 2 * b0 = 13 * w := hw
    refine ⟨b0 + w, w, ?_⟩
    have e : (13 : Int) * gd2 11 (b0 + w) w = 13 * (p : Int) := by
      have c : gd2 11 (b0 + w) w * 13 = gd1 11 a b0 := by
        rw [show a = 2 * b0 + 13 * w by rw [← hw']; lib_int]; unfold gd1 gd2; lib_int
      rw [show (13 : Int) * gd2 11 (b0 + w) w = gd2 11 (b0 + w) w * 13 by lib_int, c, hb0]; lib_int
    exact cancel_int (natCast_ne (p := 13) (by decide)) e
  cases euclid_int P13.2 hm with
  | inl h' => exact key b h h'
  | inr h' =>
    obtain ⟨c, hc⟩ := h'
    have hc' : a + 2 * b = 13 * c := hc
    exact key (-b) (by unfold gd1 at h ⊢; rw [show -b * -b = b * b by lib_int]; exact h)
      ⟨c, by show a - 2 * -b = 13 * c; rw [show a - 2 * -b = a + 2 * b by lib_int, hc']⟩

theorem d19 {p : Nat} {a b : Int} (h : gd1 11 a b = (p : Int) * 19) : ∃ u v : Int, gd2 11 u v = (p : Int) := by
  have hm : IDv ((19 : Nat) : Int) ((a - 4 * b) * (a + 4 * b)) := ⟨(p : Int) - 2 * (b * b), by
    show (a - 4 * b) * (a + 4 * b) = 19 * ((p : Int) - 2 * (b * b))
    have e : (a - 4 * b) * (a + 4 * b) = gd1 11 a b - 38 * (b * b) := by unfold gd1; lib_int
    rw [e, h]; lib_int⟩
  have key : ∀ b0 : Int, gd1 11 a b0 = (p : Int) * 19 → IDv ((19 : Nat) : Int) (a - 4 * b0) → ∃ u v : Int, gd2 11 u v = (p : Int) := by
    intro b0 hb0 ⟨w, hw⟩
    have hw' : a - 4 * b0 = 19 * w := hw
    refine ⟨b0 + 2 * w, w, ?_⟩
    have e : (19 : Int) * gd2 11 (b0 + 2 * w) w = 19 * (p : Int) := by
      have c : gd2 11 (b0 + 2 * w) w * 19 = gd1 11 a b0 := by
        rw [show a = 4 * b0 + 19 * w by rw [← hw']; lib_int]; unfold gd1 gd2; lib_int
      rw [show (19 : Int) * gd2 11 (b0 + 2 * w) w = gd2 11 (b0 + 2 * w) w * 19 by lib_int, c, hb0]; lib_int
    exact cancel_int (natCast_ne (p := 19) (by decide)) e
  cases euclid_int P19.2 hm with
  | inl h' => exact key b h h'
  | inr h' =>
    obtain ⟨c, hc⟩ := h'
    have hc' : a + 4 * b = 19 * c := hc
    exact key (-b) (by unfold gd1 at h ⊢; rw [show -b * -b = b * b by lib_int]; exact h)
      ⟨c, by show a - 4 * -b = 19 * c; rw [show a - 4 * -b = a + 4 * b by lib_int, hc']⟩

theorem lt_23 {p k : Nat} (h : p * k < p * 23) : k < 23 := by
  cases Nat.lt_or_ge k 23 with
  | inl h' => exact h'
  | inr h' => exact absurd (Nat.lt_of_lt_of_le h (Nat.mul_le_mul_left p h')) (Nat.lt_irrefl _)

/-- an inert q never divides a prime p with p ∣ t² + 22 -/
theorem not_dvd_root (q : Nat) (hQ : LibPrimePow.Prime q) (tab : tabQ q = true) {p : Nat} (hP : LibPrimePow.Prime p) (t : Nat)
    (ht : IDv (p : Int) ((t : Int) * t + 22)) : ¬ q ∣ p := fun hd => by
  have hq0 : 0 < q := Nat.lt_trans Nat.zero_lt_one hQ.1
  have e := prime_eq hP hQ hd
  subst e
  obtain ⟨_, h1⟩ := inertQ p hq0 tab (show IDv (p : Int) (gd1 11 (t : Int) 1) from idv_eq ht (by unfold gd1; lib_int))
  have := LibGcd.dvd_one' (idv_natAbs h1)
  rw [this] at hP; exact Nat.lt_irrefl 1 hP.1

theorem ndq (q k : Nat) (hq : 0 < q) (hk : md q k ≠ 0) : ¬ q ∣ k := ndm hq hk

/-- **Split primes.** p prime, p ∣ t² + 22 ⇒ p = g₁(u, v) or p = g₂(u, v). -/
theorem rep_of_root88 {p : Nat} (hP : LibPrimePow.Prime p) (t : Nat) (ht : IDv (p : Int) ((t : Int) * t + 22)) :
    ∃ u v : Int, gd1 11 u v = (p : Int) ∨ gd2 11 u v = (p : Int) := by
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hP.1
  have n3 := not_dvd_root 3 P3 tab3 hP t ht
  have n5 := not_dvd_root 5 P5 tab5 hP t ht
  have n7 := not_dvd_root 7 P7 tab7 hP t ht
  have n17 := not_dvd_root 17 P17 tab17 hP t ht
  obtain ⟨a, b, hne, ha, hb, hd⟩ := LibThue.thue p t hp0
  have hs := LibISqrt.isqrt_spec p
  generalize LibISqrt.isqrt p = s at hs ha hb
  have hN : IDv (p : Int) (gd1 11 a b) := idv_eq (idv_lin hd ht (a + (t : Int) * b) (b * b)) (by unfold gd1; lib_int)
  have eN : gd1 11 a b = ((a.natAbs * a.natAbs + 22 * (b.natAbs * b.natAbs) : Nat) : Int) := by
    show _ = ((a.natAbs * a.natAbs : Nat) : Int) + 22 * ((b.natAbs * b.natAbs : Nat) : Int)
    rw [← sq_natAbs, ← sq_natAbs]; unfold gd1; lib_int
  generalize hM : a.natAbs * a.natAbs + 22 * (b.natAbs * b.natAbs) = M at eN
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
  have hM23 : M < p * 23 := by
    have b1 : M ≤ 23 * (s * s) := by
      rw [← hM, show 23 * (s * s) = s * s + 22 * (s * s) by lib_nat]
      exact Nat.add_le_add (Nat.mul_le_mul ha ha) (Nat.mul_le_mul_left 22 (Nat.mul_le_mul hb hb))
    exact Nat.lt_of_le_of_lt b1 (by rw [show p * 23 = 23 * p by lib_nat]; exact Nat.mul_lt_mul_of_pos_left hsp (by decide))
  have hM0 : 0 < M := by
    cases M with
    | succ m => exact Nat.zero_lt_succ m
    | zero =>
      exfalso
      have ha0 : a.natAbs * a.natAbs = 0 := by
        cases e : a.natAbs * a.natAbs with
        | zero => rfl
        | succ w => rw [e, show w + 1 + 22 * (b.natAbs * b.natAbs) = (w + 22 * (b.natAbs * b.natAbs)) + 1 by lib_nat] at hM
                    exact Nat.noConfusion hM
      rw [ha0, Nat.zero_add] at hM
      have hb0 : b.natAbs * b.natAbs = 0 := by
        cases e : b.natAbs * b.natAbs with
        | zero => rfl
        | succ w => rw [e, show 22 * (w + 1) = (22 * w + 21) + 1 by lib_nat] at hM; exact Nat.noConfusion hM
      have a0 := LibSplit11.natAbs_zero (LibTwoSqUniq.zero_of_sq _ ha0)
      have b0 := LibSplit11.natAbs_zero (LibTwoSqUniq.zero_of_sq _ hb0)
      cases hne with
      | inl h => exact h a0
      | inr h => exact h b0
  obtain ⟨k, hk⟩ := idv_natAbs hN
  have hk23 : k < 23 := lt_23 (by rw [← show M = p * k from hk]; exact hM23)
  have hMk : gd1 11 a b = (p : Int) * (k : Int) := by
    rw [eN, show M = p * k from hk]; rfl
  match k, hk23, hMk with
  | 0, _, _ => exfalso; rw [show M = p * 0 from hk, Nat.mul_zero] at hM0; exact Nat.lt_irrefl 0 hM0
  | 1, _, h1 => exact ⟨a, b, Or.inl (by rw [show gd1 11 a b = (p : Int) * 1 from h1]; lib_int)⟩
  | 2, _, h' =>
    obtain ⟨u, v, e⟩ := half1 1 (show gd1 11 a b = (p : Int) * (2 * 1) from h')
    exact ⟨u, v, Or.inr (by rw [e]; lib_int)⟩
  | 3, _, h' => exact absurd (contra 3 P3 tab3 n3 1 (ndq 3 1 (by decide) (by decide)) (show gd1 11 a b = (p : Int) * ((3 : Nat) * ((1 : Nat) : Int)) from h')) id
  | 4, _, h' =>
    obtain ⟨u, v, e⟩ := half1 2 (show gd1 11 a b = (p : Int) * (2 * 2) from h')
    obtain ⟨u', v', e'⟩ := half2 1 (show gd2 11 u v = (p : Int) * (2 * 1) from e)
    exact ⟨u', v', Or.inl (by rw [e']; lib_int)⟩
  | 5, _, h' => exact absurd (contra 5 P5 tab5 n5 1 (ndq 5 1 (by decide) (by decide)) (show gd1 11 a b = (p : Int) * ((5 : Nat) * ((1 : Nat) : Int)) from h')) id
  | 6, _, h' => exact absurd (contra 3 P3 tab3 n3 2 (ndq 3 2 (by decide) (by decide)) (show gd1 11 a b = (p : Int) * ((3 : Nat) * ((2 : Nat) : Int)) from h')) id
  | 7, _, h' => exact absurd (contra 7 P7 tab7 n7 1 (ndq 7 1 (by decide) (by decide)) (show gd1 11 a b = (p : Int) * ((7 : Nat) * ((1 : Nat) : Int)) from h')) id
  | 8, _, h' =>
    obtain ⟨u, v, e⟩ := half1 4 (show gd1 11 a b = (p : Int) * (2 * 4) from h')
    obtain ⟨u', v', e'⟩ := half2 2 (show gd2 11 u v = (p : Int) * (2 * 2) from e)
    obtain ⟨u'', v'', e''⟩ := half1 1 (show gd1 11 u' v' = (p : Int) * (2 * 1) from e')
    exact ⟨u'', v'', Or.inr (by rw [e'']; lib_int)⟩
  | 9, _, h' =>
    obtain ⟨u, v, e⟩ := sq_down 3 P3 tab3 1 (show gd1 11 a b = (p : Int) * ((3 : Nat) * (3 : Nat) * 1) from h')
    exact ⟨u, v, Or.inl (by rw [e]; lib_int)⟩
  | 10, _, h' => exact absurd (contra 5 P5 tab5 n5 2 (ndq 5 2 (by decide) (by decide)) (show gd1 11 a b = (p : Int) * ((5 : Nat) * ((2 : Nat) : Int)) from h')) id
  | 11, _, h' => obtain ⟨u, v, e⟩ := d11 (show gd1 11 a b = (p : Int) * 11 from h'); exact ⟨u, v, Or.inr e⟩
  | 12, _, h' => exact absurd (contra 3 P3 tab3 n3 4 (ndq 3 4 (by decide) (by decide)) (show gd1 11 a b = (p : Int) * ((3 : Nat) * ((4 : Nat) : Int)) from h')) id
  | 13, _, h' => obtain ⟨u, v, e⟩ := d13 (show gd1 11 a b = (p : Int) * 13 from h'); exact ⟨u, v, Or.inr e⟩
  | 14, _, h' => exact absurd (contra 7 P7 tab7 n7 2 (ndq 7 2 (by decide) (by decide)) (show gd1 11 a b = (p : Int) * ((7 : Nat) * ((2 : Nat) : Int)) from h')) id
  | 15, _, h' => exact absurd (contra 5 P5 tab5 n5 3 (ndq 5 3 (by decide) (by decide)) (show gd1 11 a b = (p : Int) * ((5 : Nat) * ((3 : Nat) : Int)) from h')) id
  | 16, _, h' =>
    obtain ⟨u, v, e⟩ := half1 8 (show gd1 11 a b = (p : Int) * (2 * 8) from h')
    obtain ⟨u', v', e'⟩ := half2 4 (show gd2 11 u v = (p : Int) * (2 * 4) from e)
    obtain ⟨u'', v'', e''⟩ := half1 2 (show gd1 11 u' v' = (p : Int) * (2 * 2) from e')
    obtain ⟨u3, v3, e3⟩ := half2 1 (show gd2 11 u'' v'' = (p : Int) * (2 * 1) from e'')
    exact ⟨u3, v3, Or.inl (by rw [e3]; lib_int)⟩
  | 17, _, h' => exact absurd (contra 17 P17 tab17 n17 1 (ndq 17 1 (by decide) (by decide)) (show gd1 11 a b = (p : Int) * ((17 : Nat) * ((1 : Nat) : Int)) from h')) id
  | 18, _, h' =>
    obtain ⟨u, v, e⟩ := sq_down 3 P3 tab3 2 (show gd1 11 a b = (p : Int) * ((3 : Nat) * (3 : Nat) * 2) from h')
    obtain ⟨u', v', e'⟩ := half1 1 (show gd1 11 u v = (p : Int) * (2 * 1) from e)
    exact ⟨u', v', Or.inr (by rw [e']; lib_int)⟩
  | 19, _, h' => obtain ⟨u, v, e⟩ := d19 (show gd1 11 a b = (p : Int) * 19 from h'); exact ⟨u, v, Or.inr e⟩
  | 20, _, h' => exact absurd (contra 5 P5 tab5 n5 4 (ndq 5 4 (by decide) (by decide)) (show gd1 11 a b = (p : Int) * ((5 : Nat) * ((4 : Nat) : Int)) from h')) id
  | 21, _, h' => exact absurd (contra 7 P7 tab7 n7 3 (ndq 7 3 (by decide) (by decide)) (show gd1 11 a b = (p : Int) * ((7 : Nat) * ((3 : Nat) : Int)) from h')) id
  | 22, _, h' =>
    obtain ⟨u, v, e⟩ := half1 11 (show gd1 11 a b = (p : Int) * (2 * 11) from h')
    obtain ⟨u', v', e'⟩ := d22 (show gd2 11 u v = (p : Int) * 11 from e)
    exact ⟨u', v', Or.inl e'⟩
  | k + 23, h, _ => exact absurd h (fun h' => Nat.lt_irrefl 23 (Nat.lt_of_le_of_lt (Nat.le_add_left 23 k) h'))

end LibSplit88

#print axioms LibSplit88.inertQ
#print axioms LibSplit88.contra
#print axioms LibSplit88.half1
#print axioms LibSplit88.half2
#print axioms LibSplit88.d13
#print axioms LibSplit88.d19
#print axioms LibSplit88.rep_of_root88

#print axioms LibSplit88.tab3
#print axioms LibSplit88.tab5
#print axioms LibSplit88.tab7
#print axioms LibSplit88.tab17
#print axioms LibSplit88.P3
#print axioms LibSplit88.P5
#print axioms LibSplit88.P7
#print axioms LibSplit88.P11
#print axioms LibSplit88.P13
#print axioms LibSplit88.P17
#print axioms LibSplit88.P19
#print axioms LibSplit88.cast_g1N
#print axioms LibSplit88.ndm
#print axioms LibSplit88.prime_eq
#print axioms LibSplit88.sq_down
#print axioms LibSplit88.P2
#print axioms LibSplit88.n2_11
#print axioms LibSplit88.d11
#print axioms LibSplit88.n11_2
#print axioms LibSplit88.d22
#print axioms LibSplit88.lt_23
#print axioms LibSplit88.not_dvd_root
#print axioms LibSplit88.ndq
