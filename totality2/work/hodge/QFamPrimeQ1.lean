/-
  hodge/QFamPrimeQ1.lean — T41 cycle 1013 (goal G612c): the remaining case k = q + 1 prime of G612. Then L = qk − qa
  ≡ a (mod k), so every entry x of c = [a + i k (i < q)] ⊔ [L] has the same pad: k ∣ x + (k − a). A balanced part A has
  2ΣA = |A|qk, hence k ∣ 2|A|(k − a), so k ∣ |A| — impossible for 0 < |A| ≤ q < k. Hence QFam(q, q+1, a) is
  indecomposable for prime q + 1 ≥ 3 (computed first: q = 2, 4, 6, 10). With QFamPrime: G612 holds for every prime
  k > q.

  Lean 4 core plus hodge/QFamPrime (gs, tsum_one, mem_cc, mem_lt, dvd_of_add, splits machinery).
-/
import hodge.QFamPrime

namespace QFamPrimeQ1
open Indecomp Q4Conv PermSum LibGcd QFamPrime

theorem pad1_dvd (q k a : Nat) (hk : k = q + 1) (hak : a < k) (x : Nat) (hx : x ∈ cc q k a) : k ∣ x + (k - a) := by
  have ⟨d, hd⟩ := LibGcd.le_dest (Nat.le_of_lt hak)
  have hka : k - a = d := by rw [hd, Nat.add_comm a d, ModHand.add_sub' d a]
  rw [hka]
  cases mem_cc q k a x hx with
  | inl h =>
    have ⟨i, _, e⟩ := h
    rw [← e]; exact ⟨i + 1, by rw [hd]; lib_nat⟩
  | inr h =>
    rw [h]
    have e := L_add q k a hak
    -- L + qa = qk, k = a + d, k = q + 1  ⇒  L + d = k d
    refine ⟨d, ?_⟩
    have e2 : (L q k a + d) + (q + 1) * a = k * d + (q + 1) * a := by
      have e3 : (L q k a + d) + (q + 1) * a = (L q k a + q * a) + (a + d) := by lib_nat
      rw [e3, e, ← hd]
      rw [show q * k + k = (q + 1) * k by lib_nat, ← hk, hd]; lib_nat
    exact (BalAppend.add_cancel _ _ _ (by rw [Nat.add_comm _ ((q + 1) * a), Nat.add_comm (k * d)] at e2; exact e2))

theorem sum_pad1 (q k a : Nat) (hk : k = q + 1) (hak : a < k) :
    ∀ (A : List Nat), (∀ x, x ∈ A → x ∈ cc q k a) → k ∣ gs (fun x => x) A + A.length * (k - a)
  | [], _ => ⟨0, by show 0 + 0 * (k - a) = k * 0; lib_nat⟩
  | x :: A, h => by
    have h1 := pad1_dvd q k a hk hak x (h x (List.Mem.head _))
    have h2 := sum_pad1 q k a hk hak A (fun y hy => h y (List.Mem.tail _ hy))
    have e : gs (fun x => x) (x :: A) + (A.length + 1) * (k - a)
        = (x + (k - a)) + (gs (fun x => x) A + A.length * (k - a)) := by
      show x + gs (fun x => x) A + (A.length + 1) * (k - a) = _; rw [Nat.succ_mul]; lib_nat
    show k ∣ gs (fun x => x) (x :: A) + (A.length + 1) * (k - a)
    rw [e]; exact dvd_add' h1 h2

/-- G612c: QFam(q, q + 1, a) is indecomposable when q + 1 is prime (q ≥ 2) -/
theorem qfam_indec_q1 (q k a : Nat) (hk : k = q + 1) (hq : 2 ≤ q) (hp : ∀ d, d ∣ k → d = 1 ∨ d = k)
    (ha : 0 < a) (hak : a < k) : indec (q * k) (cc q k a) = true := by
  have hq1 : 1 ≤ q := Nat.le_trans (Nat.le_succ 1) hq
  cases hind : indec (q * k) (cc q k a) with
  | true => rfl
  | false =>
    exfalso
    cases all_false _ (splits (cc q k a)) hind with
    | intro sp hsp =>
      have hpr := splits_props (cc q k a) sp.1 sp.2 hsp.1
      have hf : (sp.1.isEmpty || sp.2.isEmpty || !(bal (q * k) sp.1 && bal (q * k) sp.2)) = false := hsp.2
      cases h1 : sp.1.isEmpty with
      | true => rw [h1] at hf; exact nomatch hf
      | false => cases h2 : sp.2.isEmpty with
        | true => rw [h1, h2] at hf; exact nomatch hf
        | false => cases hA : bal (q * k) sp.1 with
          | false => rw [h1, h2, hA] at hf; exact nomatch hf
          | true =>
            have hk3 : 2 ≤ q * k := Nat.le_trans hq (by
              have := Nat.mul_le_mul_left q (show 1 ≤ k by rw [hk]; exact Nat.succ_le_succ (Nat.zero_le q))
              rw [Nat.mul_one] at this; exact this)
            have ⟨n, hn⟩ := LibGcd.le_dest hk3
            have hA' : bal (n + 2) sp.1 = true := by rw [Nat.add_comm n 2, ← hn]; exact hA
            have g1 := APPairIrrGen.units_one n
              (fun t => Nat.beq (tsum (n + 2) t sp.1 + tsum (n + 2) t sp.1) (sp.1.length * (n + 2))) hA'
            have eq1 := Nat.eq_of_beq_eq_true g1
            rw [show n + 2 = q * k by rw [hn, Nat.add_comm]] at eq1
            rw [tsum_one (q * k) sp.1 (fun x hx => mem_lt q k a ha hak hq1 x (hpr.2.1 x hx))] at eq1
            have d1 := sum_pad1 q k a hk hak sp.1 hpr.2.1
            have d2 := dvd_add' d1 d1
            rw [show gs (fun x => x) sp.1 + sp.1.length * (k - a) + (gs (fun x => x) sp.1 + sp.1.length * (k - a))
              = (gs (fun x => x) sp.1 + gs (fun x => x) sp.1) + 2 * (sp.1.length * (k - a)) by lib_nat] at d2
            have d3 : k ∣ gs (fun x => x) sp.1 + gs (fun x => x) sp.1 := ⟨sp.1.length * q, by rw [eq1]; lib_nat⟩
            have d4 := dvd_of_add k _ _ (by rw [Nat.add_comm] at d2; exact d2) d3
            have ⟨d, hd⟩ := LibGcd.le_dest (Nat.le_of_lt hak)
            have hka : k - a = d := by rw [hd, Nat.add_comm a d, ModHand.add_sub' d a]
            rw [hka] at d4
            have hlc : (cc q k a).length = q + 1 := by
              show (gl (fun i => a + i * k) q ++ [L q k a]).length = q + 1
              rw [len_app1, gl_len]
            have hAB := hpr.1
            rw [hlc] at hAB
            have hBpos : 1 ≤ sp.2.length := by
              cases hB0 : sp.2 with
              | nil => rw [hB0] at h2; exact nomatch h2
              | cons _ _ => exact Nat.succ_le_succ (Nat.zero_le _)
            have hApos : 0 < sp.1.length := by
              cases hA0 : sp.1 with
              | nil => rw [hA0] at h1; exact nomatch h1
              | cons _ _ => exact Nat.succ_pos _
            have hAq : sp.1.length < k := by
              have : sp.1.length + 1 ≤ sp.1.length + sp.2.length := Nat.add_le_add_left hBpos _
              rw [hAB, ← hk] at this; exact this
            cases euclid_prime hp d4 with
            | inl h => exact not_dvd_small (Nat.succ_pos 1) (by rw [hk]; exact Nat.succ_lt_succ hq) h
            | inr h => cases euclid_prime hp h with
              | inl h' => exact not_dvd_small hApos hAq h'
              | inr h' =>
                have dpos : 0 < d := by
                  cases d with
                  | zero => rw [Nat.add_zero] at hd; rw [hd] at hak; exact absurd hak (Nat.lt_irrefl a)
                  | succ d => exact Nat.succ_pos d
                exact not_dvd_small dpos (by rw [hd]; exact Nat.lt_add_of_pos_left ha) h'

end QFamPrimeQ1

#print axioms QFamPrimeQ1.pad1_dvd
#print axioms QFamPrimeQ1.sum_pad1
#print axioms QFamPrimeQ1.qfam_indec_q1
