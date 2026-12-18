/-
  ym/Cover08T8B — T45, G1 + G2c: every β ∈ [0, 8] and every truncation Kk' = 40 + m: the 4D Migdal flow (L = 10) from
  the Wilson weight enters Cone(2⁻⁸) and stays there forever, uniformly in m (final check q = 8; S = 2⁶⁰⁰ / 2^{PB_B}).
    t ≤ 1/2        CertCover29T.cover01T  (interval certificates, base Kk = 29, tail 2⁻⁸⁴), m' = 11 + m
    1/2 ≤ t ≤ 2    TMCoverPA8.cover_mid    (degree-12 Taylor models, base Kk = 29, tail 2⁻⁸⁴, S = 2³⁰⁰)
    2 ≤ t ≤ 4      TMCoverPB8.cover_mid    (degree-20 Taylor models, base Kk = 40, tail 2⁻¹⁵⁰, S = 2⁵⁰⁰)
  Lean 4 core only, no axioms.
-/
import ym.CertCover29T8
import ym.TMCoverPA8B
import ym.TMCoverPB8B
import ym.CoverBridge
import ym.CoverBridge2
import ym.TruncCert40


set_option exponentiation.threshold 4096
set_option maxRecDepth 100000

namespace Cover08T8B

open YMChain SU2Char CertCover MigdalCone LinkIntegral

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

theorem pad_eq (h : R) (hh : K.add h h = K.one) (A B : Nat) :
    K.mul (cN K (2 ^ (A + B))) (pwR K h B) = cN K (2 ^ A) := by
  rw [GapInputs.cN_pow2, GapInputs.cN_pow2, GKS.pwR_add, K.mul_assoc, GapInputs.pow2_h K h hh B, K.mul_comm, K.one_mul]

/-- **Every β ∈ [0, 8], uniformly in the truncation 40 + m.** -/
theorem cover08T8 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h)
    (t : R) (ht0 : O.le K.zero t) (ht : O.le t (cN K 4)) (m : Nat) :
    ∃ k, k ≤ 30 ∧ ∀ j, ConeBound.Bd K O (pwR K h 8) 0
      (K.one :: MigdalCone.mkIt K O F 10 (WilsonCone.wl K O F t (40 + m) 11).tail (k + j)) := by
  have em : 29 + (11 + m) = 40 + m := by lib_nat
  cases O.le_total t (rat K O F 1 2) with
  | inl hle =>
    obtain ⟨k, hk9, hk⟩ := CertCover29T8.cover01T8 K O F h1 h10 h hh h0 t ht0 hle ht (11 + m)
    rw [em] at hk; exact ⟨k, Nat.le_trans hk9 (by decide), hk⟩
  | inr hge =>
    cases O.le_total t (cN K 2) with
    | inl hle2 =>
      have tl := fun n => TruncCert.tail_hyp K O F h1 h10 h hh h0 t ht0 ht (11 + m) n
      rw [em] at tl
      obtain ⟨k, hk, hb⟩ := TMCoverPA8B.cover_midB K O F h1 h10 h hh h0 t
        (CoverBridge.half_le K O F h1 h10 (2 ^ 599) t hge)
        (CoverBridge.le_two K O h1 (2 ^ 600) t hle2)
        (pwR K h 84) (pad_eq K h hh 516 84) (40 + m) (fun n => (tl n).1) (fun n => (tl n).2)
      exact ⟨k, Nat.le_trans hk (by decide), hb⟩
    | inr hge2 =>
      have tl := fun n => TruncCert40.tail_hyp K O F h1 h10 h hh h0 t ht0 ht m n
      exact TMCoverPB8B.cover_midB K O F h1 h10 h hh h0 t
        (CoverBridge2.ge_c K O h1 (2 ^ 700) 2 t hge2) (CoverBridge2.le_c K O h1 (2 ^ 700) 4 t ht)
        (pwR K h 150) (pad_eq K h hh 550 150) (40 + m) (fun n => (tl n).1) (fun n => (tl n).2)

end Cover08T8B

#print axioms Cover08T8B.cover08T8
