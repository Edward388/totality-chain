/-
  ym/CertCover — T45, middle range: the 4D Migdal flow from the Wilson weight for every β ∈ [0, 3/4].

  Seven interval certificates (CertI1–CertI7, emitted by work/cert/emit_leanI.py, kernel-checked) cover
  t = β/2 ∈ [0,1/8], [1/8,1/4], [1/4,9/32], [9/32,5/16], [5/16,11/32], [11/32,23/64], [23/64,3/8]
  (CertWilson.certified_interval: the character coefficients increase with t, so brackets at the endpoints bracket
  every t in between). cover: for every t ∈ [0, 3/8] the flow (truncation Kk = 30, lists of length 11) enters
  Cone(1/16) after at most 6 steps and stays there forever. Wider intervals fail (interval widths multiply each step);
  β ≥ 1 needs correlated (affine/Taylor) arithmetic — not attempted.

  Lean 4 core only, no axioms.
-/
import ym.CertI1
import ym.CertI2
import ym.CertI3
import ym.CertI4
import ym.CertI5
import ym.CertI6
import ym.CertI7

namespace CertCover

open YMChain LinkIntegral SU2Char CertData

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

/-- the rational a/b in the field -/
def rat (a b : Nat) : R := K.mul (cN K a) (F.inv (cN K b))

theorem rat_eq (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (a b : Nat) (hb : 1 ≤ b) :
    K.mul (rat K O F a b) (cN K b) = cN K a := by
  have bp := SU2CharExp.pos_of_ge_one K O h1 h10 b hb
  show K.mul (K.mul (cN K a) (F.inv (cN K b))) (cN K b) = cN K a
  rw [K.mul_assoc, K.mul_comm (F.inv _), F.mul_inv _ bp.2, K.mul_comm, K.one_mul]

theorem rat_zero (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) : rat K O F 0 1 = K.zero := by
  show K.mul K.zero _ = K.zero; rw [K.mul_comm, DetChain.mul_zero]

theorem rat_nn (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (a b : Nat) (hb : 1 ≤ b) : O.le K.zero (rat K O F a b) := by
  have bp := SU2CharExp.pos_of_ge_one K O h1 h10 b hb
  exact O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 a) (F.inv_pos _ bp.1 bp.2)

/-- **Every β ∈ [0, 3/4]: the 4D Migdal flow from the Wilson weight enters Cone(1/16) and stays there forever.** -/
theorem cover (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h)
    (t : R) (ht0 : O.le K.zero t) (ht : O.le t (rat K O F 3 8)) :
    ∃ k, k ≤ 6 ∧ ∀ j, ConeBound.Bd K O (pwR K h 4) 0
      (K.one :: MigdalCone.mkIt K O F 10 (WilsonCone.wl K O F t 30 11).tail (k + j)) := by
  cases O.le_total t (rat K O F 1 8) with
  | inl hle1 =>
    exact ⟨2, by decide, iv1_forever K O F h1 h10 h hh h0 t (rat K O F 0 1) (rat K O F 1 8)
      (rat_nn K O F h1 h10 0 1 (by decide)) (by rw [rat_zero K O F h1 h10]; exact ht0) hle1
      (rat_eq K O F h1 h10 0 1 (by decide)) (rat_eq K O F h1 h10 1 8 (by decide))⟩
  | inr hc1 =>
    cases O.le_total t (rat K O F 1 4) with
    | inl hle2 =>
      exact ⟨4, by decide, iv2_forever K O F h1 h10 h hh h0 t (rat K O F 1 8) (rat K O F 1 4)
        (rat_nn K O F h1 h10 1 8 (by decide)) hc1 hle2
        (rat_eq K O F h1 h10 1 8 (by decide)) (rat_eq K O F h1 h10 1 4 (by decide))⟩
    | inr hc2 =>
      cases O.le_total t (rat K O F 9 32) with
      | inl hle3 =>
        exact ⟨3, by decide, iv3_forever K O F h1 h10 h hh h0 t (rat K O F 1 4) (rat K O F 9 32)
          (rat_nn K O F h1 h10 1 4 (by decide)) hc2 hle3
          (rat_eq K O F h1 h10 1 4 (by decide)) (rat_eq K O F h1 h10 9 32 (by decide))⟩
      | inr hc3 =>
        cases O.le_total t (rat K O F 5 16) with
        | inl hle4 =>
          exact ⟨4, by decide, iv4_forever K O F h1 h10 h hh h0 t (rat K O F 9 32) (rat K O F 5 16)
            (rat_nn K O F h1 h10 9 32 (by decide)) hc3 hle4
            (rat_eq K O F h1 h10 9 32 (by decide)) (rat_eq K O F h1 h10 5 16 (by decide))⟩
        | inr hc4 =>
          cases O.le_total t (rat K O F 11 32) with
          | inl hle5 =>
            exact ⟨5, by decide, iv5_forever K O F h1 h10 h hh h0 t (rat K O F 5 16) (rat K O F 11 32)
              (rat_nn K O F h1 h10 5 16 (by decide)) hc4 hle5
              (rat_eq K O F h1 h10 5 16 (by decide)) (rat_eq K O F h1 h10 11 32 (by decide))⟩
          | inr hc5 =>
            cases O.le_total t (rat K O F 23 64) with
            | inl hle6 =>
              exact ⟨4, by decide, iv6_forever K O F h1 h10 h hh h0 t (rat K O F 11 32) (rat K O F 23 64)
                (rat_nn K O F h1 h10 11 32 (by decide)) hc5 hle6
                (rat_eq K O F h1 h10 11 32 (by decide)) (rat_eq K O F h1 h10 23 64 (by decide))⟩
            | inr hc6 =>
              exact ⟨4, by decide, iv7_forever K O F h1 h10 h hh h0 t (rat K O F 23 64) (rat K O F 3 8)
                (rat_nn K O F h1 h10 23 64 (by decide)) hc6 ht
                (rat_eq K O F h1 h10 23 64 (by decide)) (rat_eq K O F h1 h10 3 8 (by decide))⟩

end CertCover

#print axioms CertCover.cover
