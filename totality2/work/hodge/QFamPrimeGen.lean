/-
  hodge/QFamPrimeGen.lean — T41 cycle 1019 (goal G678): G612 for composite k. If some prime p divides k with
  p > q + 1 and p ∤ a, then QFam(q, k, a) = [a + i k (i < q)] ⊔ [qk − qa] is indecomposable (qfam_indec_gen).
  Same pads as QFamPrime (k − a on the orbit, q a on L), now read modulo p via PadCriterion.pad_indec:
    e = #L in A = 0:  p ∣ 2 s (k − a) and p ∤ k − a (as p ∣ k, p ∤ a) ⇒ p ∣ s, 0 < s ≤ q < p;
    e = 1:            p ∣ 2 (r + 1) a with q = s + 1 + r ⇒ p ∣ r + 1, 0 < r + 1 ≤ q < p.
  Computed first: q = 2, 3, 4 with k = 25, 35, 49, 55, 77 (all a) indecomposable.

  Lean 4 core plus hodge/PadCriterion, hodge/QFamPrime.
-/
import hodge.PadCriterion

namespace QFamPrimeGen
open Indecomp Q4Conv PermSum LibGcd QFamPrime PadCriterion

section Fam
variable (q k a p : Nat) (hp : ∀ d, d ∣ p → d = 1 ∨ d = p) (hpk : p ∣ k) (hqp : q + 1 < p) (hpa : ¬ p ∣ a)
  (ha : 0 < a) (hak : a < k)

include hp hpk hqp hpa hak in
theorem orb_ne_gen (i : Nat) (hi : i < q) : a + i * k ≠ L q k a := by
  intro e
  have h1 := L_add q k a hak
  rw [← e] at h1
  have ⟨j, hj⟩ := LibGcd.le_dest (Nat.succ_le_of_lt hi)
  rw [hj] at h1
  have h1' : a + i * k + (i + 1 + j) * a = (i + 1 + j) * k := h1
  have e2 : i * k + ((i + 1 + j + 1) * a) = i * k + ((1 + j) * k) := by
    calc i * k + ((i + 1 + j + 1) * a) = a + i * k + (i + 1 + j) * a := by lib_nat
      _ = (i + 1 + j) * k := h1'
      _ = i * k + ((1 + j) * k) := by lib_nat
  have e3 := BalAppend.add_cancel _ _ _ e2
  have hd : p ∣ (i + 1 + j + 1) * a := by
    have ⟨w, hw⟩ := hpk
    exact ⟨(1 + j) * w, by rw [e3, hw]; lib_nat⟩
  cases euclid_prime hp hd with
  | inl h =>
    have hq1 : i + 1 + j + 1 = q + 1 := by rw [hj]
    rw [hq1] at h
    exact not_dvd_small (Nat.succ_pos q) hqp h
  | inr h => exact hpa h

include hp hpk hqp hpa hak in
theorem pad_dvd_gen (x : Nat) (hx : x ∈ cc q k a) : k ∣ x + pad q k a x := by
  cases mem_cc q k a x hx with
  | inl h =>
    have ⟨i, hi, e⟩ := h
    have hne : x ≠ L q k a := by rw [← e]; exact orb_ne_gen q k a p hp hpk hqp hpa hak i hi
    show k ∣ x + cond (Nat.beq x (L q k a)) (q * a) (k - a)
    rw [beq_false hne, ← e]
    have ⟨d, hd⟩ := LibGcd.le_dest (Nat.le_of_lt hak)
    show k ∣ a + i * k + (k - a)
    rw [hd, Nat.add_comm a d, ModHand.add_sub' d a]
    exact ⟨i + 1, by lib_nat⟩
  | inr h =>
    show k ∣ x + cond (Nat.beq x (L q k a)) (q * a) (k - a)
    rw [h, beq_self, show cond true (q * a) (k - a) = q * a from rfl, L_add q k a hak]
    exact ⟨q, Nat.mul_comm _ _⟩

include hp hpk hqp hpa hak in
theorem isL_cc_gen : gs (isL q k a) (cc q k a) = 1 := by
  have orb0 : ∀ n, n ≤ q → gs (isL q k a) (gl (fun i => a + i * k) n) = 0 := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      show cond (Nat.beq (a + n * k) (L q k a)) 1 0 + gs (isL q k a) (gl (fun i => a + i * k) n) = 0
      rw [beq_false (orb_ne_gen q k a p hp hpk hqp hpa hak n hn), ih (Nat.le_of_succ_le hn)]
      rfl
  show gs (isL q k a) (gl (fun i => a + i * k) q ++ [L q k a]) = 1
  rw [gs_app, orb0 q (Nat.le_refl q)]
  show 0 + (cond (Nat.beq (L q k a) (L q k a)) 1 0 + 0) = 1
  rw [beq_self]
  rfl

include hp hpk hqp hpa ha hak in
/-- G678: indecomposable whenever a prime p > q + 1 divides k but not a -/
theorem qfam_indec_gen (hq : 1 ≤ q) : indec (q * k) (cc q k a) = true := by
  have hk0 : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le a) hak
  have hp2 : ¬ p ∣ 2 := fun h => not_dvd_small (Nat.succ_pos 1)
    (Nat.lt_of_le_of_lt (Nat.succ_le_succ hq) hqp) h
  have ⟨d, hd⟩ := LibGcd.le_dest (Nat.le_of_lt hak)
  have hka : k - a = d := by rw [hd, Nat.add_comm a d, ModHand.add_sub' d a]
  have hpd : ¬ p ∣ d := fun h => hpa (dvd_of_add p a d (by rw [← hd]; exact hpk) h)
  have hpk' : p ≤ k := by
    have ⟨w, hw⟩ := hpk
    cases w with
    | zero => rw [Nat.mul_zero] at hw; rw [hw] at hk0; exact absurd hk0 (Nat.lt_irrefl 0)
    | succ w => rw [hw, Nat.mul_succ]; exact Nat.le_add_left _ _
  have hk2 : 2 ≤ k := Nat.le_trans (Nat.le_trans (Nat.succ_le_succ hq) (Nat.le_of_lt hqp)) hpk'
  have hm2 : 2 ≤ q * k := Nat.le_trans hk2 (by have := Nat.mul_le_mul_right k hq; rw [Nat.one_mul] at this; exact this)
  refine pad_indec (q * k) p (cc q k a) (pad q k a) hm2
    (dvd_trans' hpk ⟨q, Nat.mul_comm _ _⟩)
    (fun x hx => mem_lt q k a ha hak hq x hx)
    (fun x hx => dvd_trans' hpk (pad_dvd_gen q k a p hp hpk hqp hpa hak x hx)) ?_
  intro A B hs hA hB
  intro dv
  have hsum := splits_gs (isL q k a) (cc q k a) A B hs
  rw [isL_cc_gen q k a p hp hpk hqp hpa hak] at hsum
  have hlen := len_split q k a A
  have hlc : (cc q k a).length = q + 1 := by
    show (gl (fun i => a + i * k) q ++ [L q k a]).length = q + 1
    rw [len_app1, gl_len]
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
  have hAq : A.length ≤ q := by
    have : A.length + 1 ≤ A.length + B.length := Nat.add_le_add_left hBpos _
    rw [hAB] at this; exact Nat.le_of_succ_le_succ this
  rw [pad_split q k a A, hka] at dv
  generalize gs (isL q k a) A = e at hsum hlen dv
  generalize gs (notL q k a) A = s at hlen dv
  cases e with
  | zero =>
    have hs' : s = A.length := by rw [← hlen]; exact (Nat.zero_add s).symm
    rw [show 0 * (q * a) + s * d + (0 * (q * a) + s * d) = 2 * (s * d) by lib_nat] at dv
    cases euclid_prime hp dv with
    | inl h => exact hp2 h
    | inr h => cases euclid_prime hp h with
      | inl h' =>
        rw [hs'] at h'
        exact not_dvd_small (Nat.lt_of_lt_of_le (Nat.succ_pos 0) hApos)
          (Nat.lt_of_le_of_lt hAq (Nat.lt_trans (Nat.lt_succ_self q) hqp)) h'
      | inr h' => exact hpd h'
  | succ e' =>
    cases e' with
    | succ e'' =>
      have : 2 ≤ 1 := by rw [← hsum]; exact Nat.le_trans (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le e''))) (Nat.le_add_right _ _)
      exact absurd this (Nat.not_succ_le_self 1)
    | zero =>
      have hsq : s + 1 ≤ q := by
        have : 1 + s = A.length := hlen
        rw [Nat.add_comm] at this; rw [this]; exact hAq
      have ⟨r, hr⟩ := LibGcd.le_dest hsq
      have e6 : (0 + 1) * (q * a) + s * d + ((0 + 1) * (q * a) + s * d) = 2 * ((r + 1) * a) + (2 * s) * k := by
        rw [hr, hd]; lib_nat
      rw [e6] at dv
      have d5 := dvd_of_add p _ _ dv (dvd_trans' hpk ⟨2 * s, Nat.mul_comm _ _⟩)
      cases euclid_prime hp d5 with
      | inl h => exact hp2 h
      | inr h => cases euclid_prime hp h with
        | inl h' =>
          have rle : r + 1 ≤ q := by
            rw [hr, show s + 1 + r = (r + 1) + s by lib_nat]; exact Nat.le_add_right _ _
          exact not_dvd_small (Nat.succ_pos r) (Nat.lt_of_le_of_lt rle (Nat.lt_trans (Nat.lt_succ_self q) hqp)) h'
        | inr h' => exact hpa h'

end Fam

end QFamPrimeGen

#print axioms QFamPrimeGen.orb_ne_gen
#print axioms QFamPrimeGen.pad_dvd_gen
#print axioms QFamPrimeGen.isL_cc_gen
#print axioms QFamPrimeGen.qfam_indec_gen
