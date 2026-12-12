/-
  hodge/PadCriterion.lean — T41 cycle 1017 (goal G672): the padding criterion for indecomposability, abstract form.
  Let k ∣ m, 2 ≤ m, every entry x of c satisfy x < m and k ∣ x + P(x) for a pad function P. If no split (A, B) of c
  with A, B nonempty has k ∣ 2·Σ_{x∈A} P(x), then c is indecomposable:
    pad_indec   (∀ splits, A ≠ ∅, B ≠ ∅ → ¬ k ∣ 2 Σ_A P) ⇒ indec m c = true.
  Proof: a balanced A has 2ΣA = |A|m (unit t = 1), so k ∣ 2ΣA, and k ∣ ΣA + Σ_A P, hence k ∣ 2Σ_A P.
  QFamPrime, QFamPrimeQ1 and QFamHalfPrime are instances (with the count arithmetic as the criterion).
    sum_indec   the same with the plain sums: no nontrivial split has k ∣ 2ΣA ⇒ indecomposable
                (for an odd prime k: zero-sum-free modulo k; e.g. Open148's m = 68, 76, 148 orbits mod 17, 19, 37).

  Lean 4 core plus hodge/QFamPrime (gs, tsum_one, dvd_of_add), hodge/Q4Conv (splits_props, all_false).
-/
import hodge.QFamPrime

namespace PadCriterion
open Indecomp Q4Conv LibGcd QFamPrime

theorem sum_pad (k : Nat) (P : Nat → Nat) (c : List Nat) (hpad : ∀ x, x ∈ c → k ∣ x + P x) :
    ∀ (A : List Nat), (∀ x, x ∈ A → x ∈ c) → k ∣ gs (fun x => x) A + gs P A
  | [], _ => ⟨0, rfl⟩
  | x :: A, h => by
    have h1 := hpad x (h x (List.Mem.head _))
    have h2 := sum_pad k P c hpad A (fun y hy => h y (List.Mem.tail _ hy))
    have e : gs (fun x => x) (x :: A) + gs P (x :: A) = (x + P x) + (gs (fun x => x) A + gs P A) := by
      show x + gs (fun x => x) A + (P x + gs P A) = _; lib_nat
    rw [e]; exact dvd_add' h1 h2

theorem pad_indec (m k : Nat) (c : List Nat) (P : Nat → Nat) (hm : 2 ≤ m) (hkm : k ∣ m)
    (hlt : ∀ x, x ∈ c → x < m) (hpad : ∀ x, x ∈ c → k ∣ x + P x)
    (hcrit : ∀ A B, (A, B) ∈ splits c → A.isEmpty = false → B.isEmpty = false → ¬ k ∣ gs P A + gs P A) :
    indec m c = true := by
  cases hind : indec m c with
  | true => rfl
  | false =>
    exfalso
    cases all_false _ (splits c) hind with
    | intro sp hsp =>
      have hpr := splits_props c sp.1 sp.2 hsp.1
      have hf : (sp.1.isEmpty || sp.2.isEmpty || !(bal m sp.1 && bal m sp.2)) = false := hsp.2
      cases h1 : sp.1.isEmpty with
      | true => rw [h1] at hf; exact nomatch hf
      | false => cases h2 : sp.2.isEmpty with
        | true => rw [h1, h2] at hf; exact nomatch hf
        | false => cases hA : bal m sp.1 with
          | false => rw [h1, h2, hA] at hf; exact nomatch hf
          | true =>
            have ⟨n, hn⟩ := LibGcd.le_dest hm
            have hA' : bal (n + 2) sp.1 = true := by rw [Nat.add_comm n 2, ← hn]; exact hA
            have g1 := APPairIrrGen.units_one n
              (fun t => Nat.beq (tsum (n + 2) t sp.1 + tsum (n + 2) t sp.1) (sp.1.length * (n + 2))) hA'
            have eq1 := Nat.eq_of_beq_eq_true g1
            rw [show n + 2 = m by rw [hn, Nat.add_comm]] at eq1
            rw [tsum_one m sp.1 (fun x hx => hlt x (hpr.2.1 x hx))] at eq1
            have d1 := sum_pad k P c hpad sp.1 hpr.2.1
            have d2 := dvd_add' d1 d1
            rw [show gs (fun x => x) sp.1 + gs P sp.1 + (gs (fun x => x) sp.1 + gs P sp.1)
              = (gs P sp.1 + gs P sp.1) + (gs (fun x => x) sp.1 + gs (fun x => x) sp.1) by lib_nat] at d2
            have ⟨w, hw⟩ := hkm
            have d3 : k ∣ gs (fun x => x) sp.1 + gs (fun x => x) sp.1 := ⟨sp.1.length * w, by rw [eq1, hw]; lib_nat⟩
            exact hcrit sp.1 sp.2 hsp.1 h1 h2 (dvd_of_add k _ _ d2 d3)

/-- the sum criterion: if k ∣ m and no nontrivial split has k ∣ 2ΣA, the character is indecomposable
  (for an odd prime k: no proper nonempty sub-multiset sums to 0 mod k) -/
theorem sum_indec (m k : Nat) (c : List Nat) (hm : 2 ≤ m) (hkm : k ∣ m) (hlt : ∀ x, x ∈ c → x < m)
    (hcrit : ∀ A B, (A, B) ∈ splits c → A.isEmpty = false → B.isEmpty = false →
      ¬ k ∣ gs (fun x => x) A + gs (fun x => x) A) :
    indec m c = true := by
  cases hind : indec m c with
  | true => rfl
  | false =>
    exfalso
    cases all_false _ (splits c) hind with
    | intro sp hsp =>
      have hpr := splits_props c sp.1 sp.2 hsp.1
      have hf : (sp.1.isEmpty || sp.2.isEmpty || !(bal m sp.1 && bal m sp.2)) = false := hsp.2
      cases h1 : sp.1.isEmpty with
      | true => rw [h1] at hf; exact nomatch hf
      | false => cases h2 : sp.2.isEmpty with
        | true => rw [h1, h2] at hf; exact nomatch hf
        | false => cases hA : bal m sp.1 with
          | false => rw [h1, h2, hA] at hf; exact nomatch hf
          | true =>
            have ⟨n, hn⟩ := LibGcd.le_dest hm
            have hA' : bal (n + 2) sp.1 = true := by rw [Nat.add_comm n 2, ← hn]; exact hA
            have g1 := APPairIrrGen.units_one n
              (fun t => Nat.beq (tsum (n + 2) t sp.1 + tsum (n + 2) t sp.1) (sp.1.length * (n + 2))) hA'
            have eq1 := Nat.eq_of_beq_eq_true g1
            rw [show n + 2 = m by rw [hn, Nat.add_comm]] at eq1
            rw [tsum_one m sp.1 (fun x hx => hlt x (hpr.2.1 x hx))] at eq1
            have ⟨w, hw⟩ := hkm
            exact hcrit sp.1 sp.2 hsp.1 h1 h2 ⟨sp.1.length * w, by rw [eq1, hw]; lib_nat⟩

end PadCriterion

#print axioms PadCriterion.sum_pad
#print axioms PadCriterion.pad_indec
#print axioms PadCriterion.sum_indec
