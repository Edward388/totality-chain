/-
  hodge/QFamHalfGen.lean — T41 cycle 1051 (goal G699): the half-twisted orbit characters for composite k. If a prime
  p > 2q + 1 divides k (q = 2r) and p ∤ a, then [a + i k (i < q)] ⊔ [h + q a, m − 2 q a] (m = q k = 2h, q a < h) is
  indecomposable (qfamhalf_indec_gen). The pads of QFamHalfPrime read modulo p via PadCriterion.pad_indec;
  p ∤ k − a since p ∣ k and p ∤ a. Covers the Open148 m = 152 representatives (k = 38, p = 19).

  Lean 4 core plus hodge/QFamHalfPrime (V1, V2, ch, padH, padH_split, len3, memH_lt), hodge/PadCriterion.
-/
import hodge.QFamHalfPrime
import hodge.PadCriterion

namespace QFamHalfGen
open Indecomp Q4Conv PermSum LibGcd QFamPrime QFamHalfPrime PadCriterion

section Fam
variable (r k a p : Nat) (hp : ∀ d, d ∣ p → d = 1 ∨ d = p) (hpk : p ∣ k) (hk : 2 * (r + r) + 1 < p) (hpa : ¬ p ∣ a)
  (hr : 1 ≤ r) (ha : 0 < a) (hak : a < k) (hqa : (r + r) * a < r * k)

include hp hpk hk hpa hr ha hak in
theorem ne1g (i : Nat) (hi : i < r + r) : a + i * k ≠ V1 r k a := by
  intro e
  have e' : a + i * k = r * k + (r + r) * a := e
  -- q − 1 = r + r1 with r = r1 + 1
  cases r with
  | zero => exact absurd hr (Nat.lt_irrefl 0)
  | succ r1 =>
    cases Nat.lt_or_ge i (r1 + 1) with
    | inl hlt =>
      -- i k < (r1+1) k ≤ rhs − a
      have h1 : i * k < (r1 + 1) * k := Nat.mul_lt_mul_of_pos_right hlt (Nat.lt_trans ha hak)
      have h2 : a + i * k < a + (r1 + 1) * k := Nat.add_lt_add_left h1 a
      have h3 : a + (r1 + 1) * k ≤ (r1 + 1) * k + (r1 + 1 + (r1 + 1)) * a := by
        rw [Nat.add_comm a]
        exact Nat.add_le_add_left (by
          rw [show (r1 + 1 + (r1 + 1)) * a = a + (r1 + r1 + 1) * a by lib_nat]; exact Nat.le_add_right a _) _
      rw [e'] at h2; exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h2 h3)
    | inr hge =>
      have ⟨j, hj⟩ := LibGcd.le_dest hge
      rw [hj] at e'
      -- a + (r1+1+j) k = (r1+1) k + (2r1+2) a  ⇒  j k = (2 r1 + 1) a
      have e2 : (r1 + 1) * k + a + j * k = (r1 + 1) * k + a + (r1 + r1 + 1) * a := by
        calc (r1 + 1) * k + a + j * k = a + (r1 + 1 + j) * k := by lib_nat
          _ = (r1 + 1) * k + (r1 + 1 + (r1 + 1)) * a := e'
          _ = _ := by lib_nat
      have e3 := BalAppend.add_cancel _ _ _ e2
      have hd : p ∣ (r1 + r1 + 1) * a := dvd_trans' hpk ⟨j, by rw [← e3, Nat.mul_comm]⟩
      cases euclid_prime hp hd with
      | inl h =>
        have lt1 : r1 + r1 + 1 < 2 * (r1 + 1 + (r1 + 1)) + 1 := by
          rw [show 2 * (r1 + 1 + (r1 + 1)) + 1 = (r1 + r1 + 1) + ((r1 + r1 + 3) + 1) by lib_nat]
          exact Nat.lt_add_of_pos_right (Nat.succ_pos _)
        exact small_ndvd p _ (Nat.succ_pos _) (Nat.lt_trans lt1 hk) h
      | inr h => exact hpa h

include hp hpk hk hpa hqa in
theorem ne2g (i : Nat) (hi : i < r + r) : a + i * k ≠ V2 r k a := by
  intro e
  have h1 := V2_add r k a (hqa_le r k a hqa)
  rw [← e] at h1
  have ⟨j, hj⟩ := LibGcd.le_dest (Nat.succ_le_of_lt hi)
  have e2 : i * k + (2 * (r + r) + 1) * a = i * k + (1 + j) * k := by
    calc i * k + (2 * (r + r) + 1) * a = a + i * k + 2 * ((r + r) * a) := by lib_nat
      _ = (r + r) * k := h1
      _ = (i + 1 + j) * k := by rw [← hj]
      _ = _ := by lib_nat
  have e3 := BalAppend.add_cancel _ _ _ e2
  have hd : p ∣ (2 * (r + r) + 1) * a := dvd_trans' hpk ⟨1 + j, by rw [e3, Nat.mul_comm]⟩
  cases euclid_prime hp hd with
  | inl h => exact small_ndvd p _ (Nat.succ_pos _) hk h
  | inr h => exact hpa h

include hp hpk hk hpa hr hqa in
theorem ne12g : V1 r k a ≠ V2 r k a := by
  intro e
  have h1 := V2_add r k a (hqa_le r k a hqa)
  rw [← e] at h1
  have e2 : r * k + 3 * ((r + r) * a) = r * k + r * k := by
    calc r * k + 3 * ((r + r) * a) = V1 r k a + 2 * ((r + r) * a) := by show _ = r * k + (r + r) * a + _; lib_nat
      _ = (r + r) * k := h1
      _ = _ := by lib_nat
  have e3 := BalAppend.add_cancel _ _ _ e2
  have hd : p ∣ 3 * ((r + r) * a) := dvd_trans' hpk ⟨r, by rw [e3, Nat.mul_comm]⟩
  have hq0 : 0 < r + r := Nat.lt_of_lt_of_le hr (Nat.le_add_right r r)
  have hqk : r + r < p := Nat.lt_trans (Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
    (show r + r + 1 ≤ 2 * (r + r) + 1 by rw [show 2 * (r + r) + 1 = (r + r + 1) + (r + r) by lib_nat]; exact Nat.le_add_right _ _)) hk
  cases euclid_prime hp hd with
  | inl h =>
    have h3le : 3 ≤ 2 * (r + r) + 1 := by
      have ⟨t, ht⟩ := LibGcd.le_dest hr
      rw [ht, show 2 * (1 + t + (1 + t)) + 1 = 3 + (4 * t + 2) by lib_nat]
      exact Nat.le_add_right _ _
    have h3 : 3 < p := Nat.lt_of_le_of_lt h3le hk
    exact small_ndvd p 3 (Nat.succ_pos 2) h3 h
  | inr h => cases euclid_prime hp h with
    | inl h' => exact small_ndvd p _ hq0 hqk h'
    | inr h' => exact hpa h'

include hp hpk hk hpa hr ha hak hqa in
theorem padH_dvdg (x : Nat) (hx : x ∈ ch r k a) : k ∣ x + padH r k a x := by
  have ⟨d, hd, hkd, _⟩ := kd k a hak
  cases mem_ch r k a x hx with
  | inl h =>
    have ⟨i, hi, e⟩ := h
    have n1 : x ≠ V1 r k a := by rw [← e]; exact ne1g r k a p hp hpk hk hpa hr ha hak i hi
    have n2 : x ≠ V2 r k a := by rw [← e]; exact ne2g r k a p hp hpk hk hpa hqa i hi
    show k ∣ x + cond (Nat.beq x (V1 r k a)) _ (cond (Nat.beq x (V2 r k a)) _ (k - a))
    rw [beq_false n1, beq_false n2]
    show k ∣ x + (k - a)
    rw [hkd, ← e]
    exact ⟨i + 1, by rw [hd]; lib_nat⟩
  | inr h => cases h with
    | inl h1 =>
      show k ∣ x + cond (Nat.beq x (V1 r k a)) ((r + r) * (k - a)) _
      rw [h1, beq_self, hkd]
      exact ⟨r + (r + r), by show r * k + (r + r) * a + (r + r) * d = _; rw [hd]; lib_nat⟩
    | inr h2 =>
      show k ∣ x + cond (Nat.beq x (V1 r k a)) _ (cond (Nat.beq x (V2 r k a)) (2 * ((r + r) * a)) _)
      rw [h2, beq_false (fun e => ne12g r k a p hp hpk hk hpa hr hqa e.symm), beq_self]
      show k ∣ V2 r k a + 2 * ((r + r) * a)
      rw [V2_add r k a (hqa_le r k a hqa)]
      exact ⟨r + r, Nat.mul_comm _ _⟩

include hp hpk hk hpa hr ha hak hqa in
theorem counts_chg : gs (is1 r k a) (ch r k a) = 1 ∧ gs (is2 r k a) (ch r k a) = 1 := by
  have orb0 : ∀ n, n ≤ r + r → gs (is1 r k a) (gl (fun i => a + i * k) n) = 0 ∧ gs (is2 r k a) (gl (fun i => a + i * k) n) = 0 := by
    intro n
    induction n with
    | zero => intro _; exact ⟨rfl, rfl⟩
    | succ n ih =>
      intro hn
      have ⟨i1, i2⟩ := ih (Nat.le_of_succ_le hn)
      have b1 := beq_false (ne1g r k a p hp hpk hk hpa hr ha hak n hn)
      have b2 := beq_false (ne2g r k a p hp hpk hk hpa hqa n hn)
      constructor
      · show cond (Nat.beq (a + n * k) (V1 r k a)) 1 0 + gs (is1 r k a) (gl (fun i => a + i * k) n) = 0
        rw [b1, i1]; rfl
      · show cond (Nat.beq (a + n * k) (V1 r k a)) 0 (cond (Nat.beq (a + n * k) (V2 r k a)) 1 0)
          + gs (is2 r k a) (gl (fun i => a + i * k) n) = 0
        rw [b1, b2, i2]; rfl
  have ⟨o1, o2⟩ := orb0 (r + r) (Nat.le_refl _)
  have n12 := beq_false (fun e => ne12g r k a p hp hpk hk hpa hr hqa e.symm)
  constructor
  · show gs (is1 r k a) (gl (fun i => a + i * k) (r + r) ++ [V1 r k a, V2 r k a]) = 1
    rw [gs_app, o1]
    show 0 + (cond (Nat.beq (V1 r k a) (V1 r k a)) 1 0 + (cond (Nat.beq (V2 r k a) (V1 r k a)) 1 0 + 0)) = 1
    rw [beq_self, n12]; rfl
  · show gs (is2 r k a) (gl (fun i => a + i * k) (r + r) ++ [V1 r k a, V2 r k a]) = 1
    rw [gs_app, o2]
    show 0 + (cond (Nat.beq (V1 r k a) (V1 r k a)) 0 (cond (Nat.beq (V1 r k a) (V2 r k a)) 1 0)
      + (cond (Nat.beq (V2 r k a) (V1 r k a)) 0 (cond (Nat.beq (V2 r k a) (V2 r k a)) 1 0) + 0)) = 1
    rw [beq_self, n12, beq_self]; rfl


include hp hpk hk hpa hr ha hak hqa in
/-- G699: indecomposable whenever a prime p > 2q + 1 divides k but not a (q = 2r) -/
theorem qfamhalf_indec_gen : indec ((r + r) * k) (ch r k a) = true := by
  have hq2 : 2 ≤ r + r := Nat.add_le_add hr hr
  have h2q : (r + r) + (r + r) < p := Nat.lt_of_lt_of_le
    (show (r + r) + (r + r) < 2 * (r + r) + 1 by rw [show 2 * (r + r) + 1 = ((r + r) + (r + r)) + 1 by lib_nat]; exact Nat.lt_succ_self _)
    (Nat.le_of_lt hk)
  have ⟨d, hd, hkd, dpos⟩ := kd k a hak
  have hpd : ¬ p ∣ d := fun h => hpa (dvd_of_add p a d (by rw [← hd]; exact hpk) h)
  have hp2 : ¬ p ∣ 2 := small_ndvd p 2 (Nat.succ_pos 1) (Nat.lt_of_le_of_lt hq2 (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h2q))
  have hk0 : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le a) hak
  have hm2 : 2 ≤ (r + r) * k := Nat.le_trans hq2 (by
    have := Nat.mul_le_mul_left (r + r) (Nat.succ_le_of_lt hk0); rw [Nat.mul_one] at this; exact this)
  refine pad_indec ((r + r) * k) p (ch r k a) (padH r k a) hm2 (dvd_trans' hpk ⟨r + r, Nat.mul_comm _ _⟩)
    (fun x hx => memH_lt r k a hr ha hak hqa x hx)
    (fun x hx => dvd_trans' hpk (padH_dvdg r k a p hp hpk hk hpa hr ha hak hqa x hx)) ?_
  intro A B hs hA hB dv
  rw [padH_split r k a A, hkd] at dv
  have ⟨c1, c2⟩ := counts_chg r k a p hp hpk hk hpa hr ha hak hqa
  have s1 := splits_gs (is1 r k a) (ch r k a) A B hs
  have s2 := splits_gs (is2 r k a) (ch r k a) A B hs
  rw [c1] at s1; rw [c2] at s2
  have hl3 := len3 r k a A
  have hlc : (ch r k a).length = (r + r) + 2 := by
    show (gl (fun i => a + i * k) (r + r) ++ [V1 r k a, V2 r k a]).length = _
    rw [len_app2, gl_len]
  have hAB := (splits_props _ A B hs).1
  rw [hlc] at hAB
  have hBpos : 1 ≤ B.length := by
    cases hB0 : B with
    | nil => rw [hB0] at hB; exact nomatch hB
    | cons _ _ => exact Nat.succ_le_succ (Nat.zero_le _)
  have hApos : 1 ≤ A.length := by
    cases hA0 : A with
    | nil => rw [hA0] at hA; exact nomatch hA
    | cons _ _ => exact Nat.succ_le_succ (Nat.zero_le _)
  have hAq : A.length ≤ (r + r) + 1 := by
    have : A.length + 1 ≤ A.length + B.length := Nat.add_le_add_left hBpos _
    rw [hAB] at this; exact Nat.le_of_succ_le_succ this
  generalize gs (is1 r k a) A = e1 at s1 hl3 dv
  generalize gs (is2 r k a) A = e2 at s2 hl3 dv
  generalize gs (isO r k a) A = s at hl3 dv
  generalize r + r = q at hq2 h2q hp2 hAq hAB dv hm2 ⊢
  have hq0 : 0 < q := Nat.lt_of_lt_of_le (Nat.succ_pos 1) hq2
  have hqp : q < p := Nat.lt_of_le_of_lt (Nat.le_add_right q q) h2q
  have b1 : e1 ≤ 1 := by rw [← s1]; exact Nat.le_add_right _ _
  have b2 : e2 ≤ 1 := by rw [← s2]; exact Nat.le_add_right _ _
  have no2 : ∀ x, 2 + x ≤ 1 → False := fun x hx =>
    Nat.not_succ_le_self 1 (Nat.le_trans (Nat.le_add_right 2 x) hx)
  cases e2 with
  | succ e2' =>
    cases e2' with
    | succ x => exact no2 x (by rw [show 2 + x = x + 1 + 1 by lib_nat]; exact b2)
    | zero =>
      cases e1 with
      | succ e1' =>
        cases e1' with
        | succ x => exact no2 x (by rw [show 2 + x = x + 1 + 1 by lib_nat]; exact b1)
        | zero =>
          have hs' : s + 1 ≤ q := by
            have : 0 + 1 + (0 + 1) + s ≤ q + 1 := by rw [hl3]; exact hAq
            rw [show 0 + 1 + (0 + 1) + s = (s + 1) + 1 by lib_nat] at this
            exact Nat.le_of_succ_le_succ this
          have ⟨t, ht⟩ := LibGcd.le_dest hs'
          have e6 : (0 + 1) * (q * d) + (0 + 1) * (2 * (q * a)) + s * d
              + ((0 + 1) * (q * d) + (0 + 1) * (2 * (q * a)) + s * d) + 2 * ((1 + t) * d) = (4 * q) * k := by
            rw [hd, ht]; lib_nat
          have d5 : p ∣ ((0 + 1) * (q * d) + (0 + 1) * (2 * (q * a)) + s * d
              + ((0 + 1) * (q * d) + (0 + 1) * (2 * (q * a)) + s * d)) + 2 * ((1 + t) * d) := by
            rw [e6]; exact dvd_trans' hpk ⟨4 * q, Nat.mul_comm _ _⟩
          have d6 := dvd_of_add p _ _ (by rw [Nat.add_comm] at d5; exact d5) dv
          cases euclid_prime hp d6 with
          | inl h => exact hp2 h
          | inr h => cases euclid_prime hp h with
            | inl h' =>
              have : 1 + t ≤ q := by rw [ht, show s + 1 + t = (1 + t) + s by lib_nat]; exact Nat.le_add_right _ _
              exact small_ndvd p _ (by rw [Nat.add_comm]; exact Nat.succ_pos t) (Nat.lt_of_le_of_lt this hqp) h'
            | inr h' => exact hpd h'
      | zero =>
        have hs' : s ≤ q := by
          have : 0 + (0 + 1) + s ≤ q + 1 := by rw [hl3]; exact hAq
          rw [show 0 + (0 + 1) + s = s + 1 by lib_nat] at this
          exact Nat.le_of_succ_le_succ this
        have ⟨t, ht⟩ := LibGcd.le_dest hs'
        have e6 : 0 * (q * d) + (0 + 1) * (2 * (q * a)) + s * d
            + (0 * (q * d) + (0 + 1) * (2 * (q * a)) + s * d) + 2 * ((q + t) * d) = (4 * q) * k := by
          rw [hd, ht]; lib_nat
        have d5 : p ∣ (0 * (q * d) + (0 + 1) * (2 * (q * a)) + s * d
            + (0 * (q * d) + (0 + 1) * (2 * (q * a)) + s * d)) + 2 * ((q + t) * d) := by
          rw [e6]; exact dvd_trans' hpk ⟨4 * q, Nat.mul_comm _ _⟩
        have d6 := dvd_of_add p _ _ (by rw [Nat.add_comm] at d5; exact d5) dv
        cases euclid_prime hp d6 with
        | inl h => exact hp2 h
        | inr h => cases euclid_prime hp h with
          | inl h' =>
            have tq : t ≤ q := by rw [ht]; exact Nat.le_add_left t s
            exact small_ndvd p _ (Nat.lt_of_lt_of_le hq0 (Nat.le_add_right q t))
              (Nat.lt_of_le_of_lt (Nat.add_le_add_left tq q) h2q) h'
          | inr h' => exact hpd h'
  | zero =>
    cases e1 with
    | succ e1' =>
      cases e1' with
      | succ x => exact no2 x (by rw [show 2 + x = x + 1 + 1 by lib_nat]; exact b1)
      | zero =>
        have hs' : s ≤ q := by
          have : 0 + 1 + 0 + s ≤ q + 1 := by rw [hl3]; exact hAq
          rw [show 0 + 1 + 0 + s = s + 1 by lib_nat] at this
          exact Nat.le_of_succ_le_succ this
        rw [show (0 + 1) * (q * d) + 0 * (2 * (q * a)) + s * d + ((0 + 1) * (q * d) + 0 * (2 * (q * a)) + s * d)
          = 2 * ((q + s) * d) by lib_nat] at dv
        cases euclid_prime hp dv with
        | inl h => exact hp2 h
        | inr h => cases euclid_prime hp h with
          | inl h' =>
            exact small_ndvd p _ (Nat.lt_of_lt_of_le hq0 (Nat.le_add_right q s))
              (Nat.lt_of_le_of_lt (Nat.add_le_add_left hs' q) h2q) h'
          | inr h' => exact hpd h'
    | zero =>
      have hsA : s = A.length := by rw [← hl3]; lib_nat
      rw [show 0 * (q * d) + 0 * (2 * (q * a)) + s * d + (0 * (q * d) + 0 * (2 * (q * a)) + s * d)
        = 2 * (s * d) by lib_nat] at dv
      cases euclid_prime hp dv with
      | inl h => exact hp2 h
      | inr h => cases euclid_prime hp h with
        | inl h' =>
          rw [hsA] at h'
          exact small_ndvd p _ (Nat.lt_of_lt_of_le (Nat.succ_pos 0) hApos)
            (Nat.lt_of_le_of_lt hAq (Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.succ_le_of_lt hq0) q) h2q)) h'
        | inr h' => exact hpd h'

end Fam

end QFamHalfGen

#print axioms QFamHalfGen.ne1g
#print axioms QFamHalfGen.ne2g
#print axioms QFamHalfGen.ne12g
#print axioms QFamHalfGen.padH_dvdg
#print axioms QFamHalfGen.counts_chg
#print axioms QFamHalfGen.qfamhalf_indec_gen
