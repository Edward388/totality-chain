/-
  ym/Cover04T8B — T45, G2c: every β ∈ [0, 4] and every truncation Kk' = 29 + m: the 4D Migdal flow (L = 10) from the
  Wilson weight enters Cone(2⁻⁸) after at most 17 steps and stays there, uniformly in m (CertCover29T8.cover01T8 for t ≤ 1/2,
  TMCoverPA8B.cover_midB for 1/2 ≤ t ≤ 2; tails TruncCert.tail_hyp). Lean 4 core only, no axioms.
-/
import ym.CertCover29T8
import ym.TMCoverPA8B
import ym.CoverBridge


set_option exponentiation.threshold 4096
set_option maxRecDepth 100000

namespace Cover04T8B

open YMChain SU2Char CertCover MigdalCone LinkIntegral

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

theorem pad_eq (h : R) (hh : K.add h h = K.one) (A B : Nat) :
    K.mul (cN K (2 ^ (A + B))) (pwR K h B) = cN K (2 ^ A) := by
  rw [GapInputs.cN_pow2, GapInputs.cN_pow2, GKS.pwR_add, K.mul_assoc, GapInputs.pow2_h K h hh B, K.mul_comm, K.one_mul]

/-- **Every β ∈ [0, 4], uniformly in the truncation 29 + m.** -/
theorem cover04T8B (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h)
    (t : R) (ht0 : O.le K.zero t) (ht : O.le t (cN K 2)) (m : Nat) :
    ∃ k, k ≤ 17 ∧ ∀ j, ConeBound.Bd K O (pwR K h 8) 0
      (K.one :: MigdalCone.mkIt K O F 10 (WilsonCone.wl K O F t (29 + m) 11).tail (k + j)) := by
  have ht4 : O.le t (cN K 4) := O.le_trans _ _ _ ht (SU2CharExp.cN_mono K O h1 2 4 (by decide))
  cases O.le_total t (rat K O F 1 2) with
  | inl hle =>
    obtain ⟨k, hk9, hk⟩ := CertCover29T8.cover01T8 K O F h1 h10 h hh h0 t ht0 hle ht4 m
    exact ⟨k, Nat.le_trans hk9 (by decide), hk⟩
  | inr hge =>
    have tl := fun n => TruncCert.tail_hyp K O F h1 h10 h hh h0 t ht0 ht4 m n
    exact TMCoverPA8B.cover_midB K O F h1 h10 h hh h0 t
      (CoverBridge.half_le K O F h1 h10 (2 ^ 599) t hge)
      (CoverBridge.le_two K O h1 (2 ^ 600) t ht)
      (pwR K h 84) (pad_eq K h hh 516 84) (29 + m) (fun n => (tl n).1) (fun n => (tl n).2)

end Cover04T8B

#print axioms Cover04T8B.cover04T8B
