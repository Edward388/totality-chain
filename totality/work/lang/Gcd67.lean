/-
  lang/Gcd67 — T48/T50, T48: **gcd as a combination in ℤ[(1 + √−67)/2]** (a PID that is not norm-Euclidean).
    edh           for β ≠ 0: sα − qβ with N < N(β), and = 0 only for s = 1          (Euc67.dh_r on the two-step remainder)
    gaux          from any nonzero d = xα + yβ: either d | α, d | β, or a nonzero element of smaller norm in the ideal
    egcd_exists   d = xα + yβ dividing α and β
  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import lang.DH67

namespace Euc67

open FTAChain DetChain LibInt

theorem lt_of_mul (a N : Nat) (h : a * (N + 1) < (N + 1) * (N + 1)) : a < N + 1 := by
  cases Nat.lt_or_ge a (N + 1) with
  | inl h' => exact h'
  | inr h' => exact absurd (Nat.lt_of_lt_of_le h (Nat.mul_le_mul_right _ h')) (Nat.lt_irrefl _)

/-- **The Dedekind–Hasse step.** -/
theorem edh (α β : Int × Int) (N0 : Nat) (hβ : nrm β = N0 + 1) :
    ∃ s q : Int × Int, nrm ((Ring67.ring67 LibInt.intR).add ((Ring67.ring67 LibInt.intR).mul s α) ((Ring67.ring67 LibInt.intR).neg ((Ring67.ring67 LibInt.intR).mul q β))) < N0 + 1 ∧
      (((Ring67.ring67 LibInt.intR).add ((Ring67.ring67 LibInt.intR).mul s α) ((Ring67.ring67 LibInt.intR).neg ((Ring67.ring67 LibInt.intR).mul q β))) = (Ring67.ring67 LibInt.intR).zero → s = (Ring67.ring67 LibInt.intR).one) := by
  have hN : en β = Int.ofNat (N0 + 1) := by rw [← nrm_cast, hβ]
  generalize hS : (Ring67.ring67 LibInt.intR).mul α (cj β) = S
  obtain ⟨q2, r2, h2, b2⟩ := GaussEuclid.rnd S.2 N0
  obtain ⟨q1, t, h1, b1⟩ := GaussEuclid.rnd (2 * S.1 + r2) (2 * N0 + 1)
  have hT : Int.natAbs (2 * (S.1 + -(q1 * Int.ofNat (N0 + 1))) + r2) ≤ N0 + 1 := by
    have e : 2 * (S.1 + -(q1 * Int.ofNat (N0 + 1))) + r2 = t := by
      have e2 : Int.ofNat (2 * N0 + 1 + 1) = 2 * Int.ofNat (N0 + 1) := by show 2 * Int.ofNat N0 + 1 + 1 = 2 * (Int.ofNat N0 + 1); lib_int
      calc 2 * (S.1 + -(q1 * Int.ofNat (N0 + 1))) + r2 = (2 * S.1 + r2) + -(q1 * (2 * Int.ofNat (N0 + 1))) := by lib_int
        _ = t := by rw [h1, ← e2]; lib_int
    rw [e]; exact Nat.le_of_mul_le_mul_left (Nat.le_trans b1 (Nat.le_of_eq (by lib_nat))) (Nat.zero_lt_succ 1)
  obtain ⟨s, e, hlt, hzero⟩ := dh67_r N0 (S.1 + -(q1 * Int.ofNat (N0 + 1))) r2 b2 hT
  have hSr : S = (Ring67.ring67 LibInt.intR).add ((Ring67.ring67 LibInt.intR).mul (q1, q2) (Int.ofNat (N0 + 1), 0)) (S.1 + -(q1 * Int.ofNat (N0 + 1)), r2) := by
    apply Prod.ext
    · show S.1 = q1 * Int.ofNat (N0 + 1) + -(q2 * 0 + q2 * 0 + q2 * 0 + q2 * 0 + q2 * 0 + q2 * 0 + q2 * 0 + q2 * 0 + q2 * 0 + q2 * 0 + q2 * 0 + q2 * 0 + q2 * 0 + q2 * 0 + q2 * 0 + q2 * 0 + q2 * 0) + (S.1 + -(q1 * Int.ofNat (N0 + 1))); lib_int
    · show S.2 = q1 * 0 + q2 * Int.ofNat (N0 + 1) + q2 * 0 + r2; rw [h2]; show q2 * Int.ofNat (N0 + 1) + r2 = _; lib_int
  generalize hr : (S.1 + -(q1 * Int.ofNat (N0 + 1)), r2) = r at hSr hlt hzero
  refine ⟨s, (Ring67.ring67 LibInt.intR).add ((Ring67.ring67 LibInt.intR).mul s (q1, q2)) e, ?_, ?_⟩
  all_goals
    have key : (Ring67.ring67 LibInt.intR).mul ((Ring67.ring67 LibInt.intR).add ((Ring67.ring67 LibInt.intR).mul s α) ((Ring67.ring67 LibInt.intR).neg ((Ring67.ring67 LibInt.intR).mul ((Ring67.ring67 LibInt.intR).add ((Ring67.ring67 LibInt.intR).mul s (q1, q2)) e) β))) (cj β)
        = (Ring67.ring67 LibInt.intR).add ((Ring67.ring67 LibInt.intR).mul s r) ((Ring67.ring67 LibInt.intR).neg ((Ring67.ring67 LibInt.intR).mul e (Int.ofNat (N0 + 1), 0))) := by
      rw [show (Ring67.ring67 LibInt.intR).mul ((Ring67.ring67 LibInt.intR).add ((Ring67.ring67 LibInt.intR).mul s α) ((Ring67.ring67 LibInt.intR).neg ((Ring67.ring67 LibInt.intR).mul ((Ring67.ring67 LibInt.intR).add ((Ring67.ring67 LibInt.intR).mul s (q1, q2)) e) β))) (cj β)
          = (Ring67.ring67 LibInt.intR).add ((Ring67.ring67 LibInt.intR).mul s ((Ring67.ring67 LibInt.intR).mul α (cj β))) ((Ring67.ring67 LibInt.intR).neg ((Ring67.ring67 LibInt.intR).mul ((Ring67.ring67 LibInt.intR).add ((Ring67.ring67 LibInt.intR).mul s (q1, q2)) e) ((Ring67.ring67 LibInt.intR).mul β (cj β)))) by lib_ring,
        hS, mul_cj, hN, hSr]
      lib_ring
  · -- norm bound
    have hn : en ((Ring67.ring67 LibInt.intR).add ((Ring67.ring67 LibInt.intR).mul s α) ((Ring67.ring67 LibInt.intR).neg ((Ring67.ring67 LibInt.intR).mul ((Ring67.ring67 LibInt.intR).add ((Ring67.ring67 LibInt.intR).mul s (q1, q2)) e) β))) * Int.ofNat (N0 + 1)
        = en ((Ring67.ring67 LibInt.intR).add ((Ring67.ring67 LibInt.intR).mul s r) ((Ring67.ring67 LibInt.intR).neg ((Ring67.ring67 LibInt.intR).mul e (Int.ofNat (N0 + 1), 0)))) := by
      rw [← key, en_mul, en_cj, hN]
    apply lt_of_mul
    have : nrm ((Ring67.ring67 LibInt.intR).add ((Ring67.ring67 LibInt.intR).mul s α) ((Ring67.ring67 LibInt.intR).neg ((Ring67.ring67 LibInt.intR).mul ((Ring67.ring67 LibInt.intR).add ((Ring67.ring67 LibInt.intR).mul s (q1, q2)) e) β))) * (N0 + 1)
        = nrm ((Ring67.ring67 LibInt.intR).add ((Ring67.ring67 LibInt.intR).mul s r) ((Ring67.ring67 LibInt.intR).neg ((Ring67.ring67 LibInt.intR).mul e (Int.ofNat (N0 + 1), 0)))) := by
      apply Int.ofNat.inj
      show Int.ofNat (nrm _) * Int.ofNat (N0 + 1) = Int.ofNat (nrm _)
      rw [nrm_cast, nrm_cast]; exact hn
    rw [this]; exact hlt
  · intro h0
    apply hzero
    rw [← key, h0]; lib_ring

theorem nrm_succ (d : Int × Int) (hd : d ≠ (Ring67.ring67 LibInt.intR).zero) : ∃ N0, nrm d = N0 + 1 := by
  cases h : nrm d with
  | zero => exact absurd (nrm_zero d h) hd
  | succ N0 => exact ⟨N0, rfl⟩

theorem gaux (α β : Int × Int) : ∀ G (d x y : Int × Int), d = (Ring67.ring67 LibInt.intR).add ((Ring67.ring67 LibInt.intR).mul x α) ((Ring67.ring67 LibInt.intR).mul y β) →
    nrm d ≤ G → d ≠ (Ring67.ring67 LibInt.intR).zero →
    ∃ d' x' y', d' = (Ring67.ring67 LibInt.intR).add ((Ring67.ring67 LibInt.intR).mul x' α) ((Ring67.ring67 LibInt.intR).mul y' β) ∧ Dvd' d' α ∧ Dvd' d' β
  | 0, d, _, _, _, hG, hd => absurd (nrm_zero d (Nat.le_antisymm hG (Nat.zero_le _))) hd
  | G + 1, d, x, y, hdef, hG, hd => by
    obtain ⟨N0, hN0⟩ := nrm_succ d hd
    obtain ⟨s, q, hlt, hz⟩ := edh α d N0 hN0
    have hle : ∀ ρ, nrm ρ < N0 + 1 → nrm ρ ≤ G := fun ρ h => Nat.le_of_lt_succ (Nat.lt_of_lt_of_le h (Nat.le_trans (Nat.le_of_eq hN0.symm) hG))
    by_cases hρ : (Ring67.ring67 LibInt.intR).add ((Ring67.ring67 LibInt.intR).mul s α) ((Ring67.ring67 LibInt.intR).neg ((Ring67.ring67 LibInt.intR).mul q d)) = (Ring67.ring67 LibInt.intR).zero
    · have s1 := hz hρ
      rw [s1] at hρ
      have hα : Dvd' d α := ⟨q, by
        calc α = (Ring67.ring67 LibInt.intR).add ((Ring67.ring67 LibInt.intR).add ((Ring67.ring67 LibInt.intR).mul (Ring67.ring67 LibInt.intR).one α) ((Ring67.ring67 LibInt.intR).neg ((Ring67.ring67 LibInt.intR).mul q d))) ((Ring67.ring67 LibInt.intR).mul d q) := by lib_ring
          _ = _ := by rw [hρ]; lib_ring⟩
      obtain ⟨s', q', hlt', hz'⟩ := edh β d N0 hN0
      by_cases hρ' : (Ring67.ring67 LibInt.intR).add ((Ring67.ring67 LibInt.intR).mul s' β) ((Ring67.ring67 LibInt.intR).neg ((Ring67.ring67 LibInt.intR).mul q' d)) = (Ring67.ring67 LibInt.intR).zero
      · have s1' := hz' hρ'
        rw [s1'] at hρ'
        exact ⟨d, x, y, hdef, hα, ⟨q', by
          calc β = (Ring67.ring67 LibInt.intR).add ((Ring67.ring67 LibInt.intR).add ((Ring67.ring67 LibInt.intR).mul (Ring67.ring67 LibInt.intR).one β) ((Ring67.ring67 LibInt.intR).neg ((Ring67.ring67 LibInt.intR).mul q' d))) ((Ring67.ring67 LibInt.intR).mul d q') := by lib_ring
            _ = _ := by rw [hρ']; lib_ring⟩⟩
      · exact gaux α β G _ ((Ring67.ring67 LibInt.intR).neg ((Ring67.ring67 LibInt.intR).mul q' x)) ((Ring67.ring67 LibInt.intR).add s' ((Ring67.ring67 LibInt.intR).neg ((Ring67.ring67 LibInt.intR).mul q' y)))
          (by rw [hdef]; lib_ring) (hle _ hlt') hρ'
    · exact gaux α β G _ ((Ring67.ring67 LibInt.intR).add s ((Ring67.ring67 LibInt.intR).neg ((Ring67.ring67 LibInt.intR).mul q x))) ((Ring67.ring67 LibInt.intR).neg ((Ring67.ring67 LibInt.intR).mul q y))
        (by rw [hdef]; lib_ring) (hle _ hlt) hρ

/-- **gcd as a combination in ℤ[(1 + √−67)/2].** -/
theorem egcd_exists (α β : Int × Int) :
    ∃ d x y, d = (Ring67.ring67 LibInt.intR).add ((Ring67.ring67 LibInt.intR).mul x α) ((Ring67.ring67 LibInt.intR).mul y β) ∧ Dvd' d α ∧ Dvd' d β := by
  by_cases hb : β = (Ring67.ring67 LibInt.intR).zero
  · exact egcd_base α β hb
  · exact gaux α β (nrm β) β (Ring67.ring67 LibInt.intR).zero (Ring67.ring67 LibInt.intR).one (by lib_ring) (Nat.le_refl _) hb

end Euc67

#print axioms Euc67.lt_of_mul
#print axioms Euc67.edh
#print axioms Euc67.nrm_succ
#print axioms Euc67.gaux
#print axioms Euc67.egcd_exists
