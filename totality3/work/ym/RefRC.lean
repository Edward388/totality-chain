/-
  ym/RefRC — T45, G78g route (B): the end of the ladder in Lean terms. A route (B) reference whose head ratios are
  ≤ σ (n < N0) and whose tail ratios z_n are ≤ σ (n ≥ N0) lies in the ratio class RC(σ) (RatioStep.RC), which is the
  hypothesis hR of LadderEnd.wilson_ladder. Lean 4 core only, no axioms.
-/
import ym.RefTail
import ym.RatioStep

namespace RefRC

open YMChain LinkIntegral SU2Char HeatPair

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

/-- **the end reference is in the ratio class** -/
theorem ref_rc (h : Nat → R) (N0 : Nat) (r : R) (E : Nat) (σ : R)
    (hnn : ∀ k, O.le K.zero (co K (RefB.refL K O F h N0 r E) k))
    (hhead : ∀ n, n < N0 → O.le (co K (RefB.refL K O F h N0 r E) (n + 1)) (K.mul σ (co K (RefB.refL K O F h N0 r E) n)))
    (hz : ∀ n, N0 ≤ n → O.le (RefB.zB K O F r E n) σ) :
    RatioStep.RC K O σ (RefB.refL K O F h N0 r E) := by
  refine ⟨hnn, fun n => ?_⟩
  cases Nat.lt_or_ge n N0 with
  | inl hl => exact hhead n hl
  | inr hg =>
    rw [RefTail.ref_ratio K O F h N0 r E n hg]
    exact O.mul_le_mul_right _ _ _ (hz n hg) (hnn n)

/-- tail ratios below σ from the junction value: z nonincreasing on [N0, E] and z_{N0} ≤ σ, z ≥ 0 past the end -/
theorem tail_le (h10 : K.one ≠ K.zero) (r : R) (hr : O.le K.zero r) (hrn : r ≠ K.zero)
    (hd : ∀ k, O.le K.zero (RefB.den K O F r k)) (hdn : ∀ k, RefB.den K O F r k ≠ K.zero) (E N0 : Nat) (σ : R)
    (hσ : O.le K.zero σ) (h0 : O.le (RefB.zB K O F r E N0) σ) : ∀ j, O.le (RefB.zB K O F r E (N0 + j)) σ
  | 0 => h0
  | j + 1 => by
    cases Nat.lt_or_ge (N0 + j + 1) (E + 1) with
    | inl hl =>
      exact O.le_trans _ _ _ (RefTail.z_dec_le K O F h10 r hr hrn hd hdn E (N0 + j) (Nat.le_of_lt_succ hl))
        (tail_le h10 r hr hrn hd hdn E N0 σ hσ h0 j)
    | inr hg =>
      rw [show N0 + (j + 1) = N0 + j + 1 from rfl, RefB.zB_ge K O F r E (N0 + j + 1) (Nat.le_trans (Nat.le_succ E) hg)]
      exact hσ

end RefRC

#print axioms RefRC.ref_rc
#print axioms RefRC.tail_le
