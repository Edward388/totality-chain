/-
  lib/HalfPiUniq.lean — T46 shared library: uniqueness of π/2 in [1,2]. Every approximate zero x of the cosine
  limit Cf in [1,2] (|Cf x| ≤ a) lies near the explicit zero x_k of HalfPi:
    M(t) := h² (t h) q3   (h = 1/2, q3 = 1 − h², the decay factor of CsDecrFun)
    ak_nn                    64 (1/2)^k ≥ 0
    m_nn                     t ≥ 0 ⇒ M(t) ≥ 0
    zero_near                M(x − x_k) ≤ B and M(x_k − x) ≤ B, B = 2(a + A_k + e) + 16 e, for 0 < e ≤ 1
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HalfPi

namespace LibHalfPiUniq
open DetChain LibRing LibCS LibGron LibCauchy LibIVTRoot LibIVTBound LibExpCauchy LibSConvPoly LibMetricTop LibSeqCont
  LibExpBound LibSinCosSeries LibCsSnCauchy LibEtBound2 LibCsRootApprox LibHalfPiSeq LibCsDecr12 LibCsDecrFun LibCsTailBound
  LibHalfPi

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)
  (sgn : R → Bool) (sgn_t : ∀ x, sgn x = true → P.nn x) (sgn_f : ∀ x, sgn x = false → P.nn (K.neg x))

/-- The decay factor applied to t. -/
def M (t : R) : R := K.mul (K.mul (hv K P F) (hv K P F)) (K.mul (K.mul t (hv K P F)) (q3 K P F))

include h10 in
theorem ak_nn (k : Nat) : P.nn (Ak K P F k) :=
  P.nn_mul _ _ (P.nn_mul _ _ (LibCsSnCauchy2.s16_nn K P) (LibGeomCauchy.pw_nn K P (LibIVTRoot.hv_nn K P F h10) k))
    (P.nn_add _ _ (LibGeomCauchy.nn_two K P) (LibGeomCauchy.nn_two K P))

include h10 in
theorem m_nn {t : R} (ht : P.nn t) : P.nn (M K P F t) := by
  have hh := LibIVTRoot.hv_nn K P F h10
  exact P.nn_mul _ _ (P.nn_mul _ _ hh hh) (P.nn_mul _ _ (P.nn_mul _ _ ht hh) (q3_nn K P F h10))

theorem m_neg (t : R) : M K P F (sub K K.zero t) = K.neg (M K P F t) := by
  unfold M sub; lib_ring

include h10 in
/-- Two-sided bound from one ordered case: if M(v − u) ≤ B and u ≤ v then also M(u − v) ≤ B. -/
theorem other_side {u v B : R} (huv : le K P u v) (hB : le K P (M K P F (sub K v u)) B) :
    le K P (M K P F (sub K u v)) B := by
  have h0 := m_nn K P F h10 huv
  have e : sub K u v = sub K K.zero (sub K v u) := by unfold sub; lib_ring
  show P.nn (sub K B (M K P F (sub K u v)))
  rw [e, m_neg K P F]
  have t := P.nn_add _ _ (P.nn_add _ _ hB h0) h0
  generalize M K P F (sub K v u) = m at t ⊢
  rw [show K.add (K.add (sub K B m) m) m = sub K B (K.neg m) by unfold sub; lib_ring] at t
  exact t

include h10 sgn_t sgn_f in
/-- **Uniqueness of π/2 in [1,2].** An approximate zero x (|Cf x| ≤ a) is within the decay bound of x_k. -/
theorem zero_near (arch : ∀ x, ∃ n, le K P x (castN K n)) (Cf Sf : R → R)
    (hC : ∀ x, P.nn x → le K P x (two K) → SConv K P (kSp K P) (cs K P F x) (Cf x))
    (hS : ∀ x, P.nn x → le K P x K.one → SConv K P (kSp K P) (sn K P F x) (Sf x))
    {x a : R} (hx1 : le K P K.one x) (hx2 : le K P x (two K)) (ha : P.nn a) (hax : Close K P a (Cf x) K.zero)
    (k : Nat) : ∀ e, PosE K P e → le K P e K.one →
      le K P (M K P F (sub K x (xs K P F sgn k)))
          (K.add (K.add (K.add a (K.add (Ak K P F k) e)) (K.add a (K.add (Ak K P F k) e))) (K.mul (S16 K) e)) ∧
      le K P (M K P F (sub K (xs K P F sgn k) x))
          (K.add (K.add (K.add a (K.add (Ak K P F k) e)) (K.add a (K.add (Ak K P F k) e))) (K.mul (S16 K) e)) :=
  fun e he he1 => by
  have hin := xs_in K P F h10 sgn k
  have hk1 := hin.1
  have hk2 := le_trans K P hin.2.1 hin.2.2
  have hAe : P.nn (K.add (Ak K P F k) e) := P.nn_add _ _ (ak_nn K P F h10 k) he.1
  have c1 : Close K P (K.add a (K.add (Ak K P F k) e)) (Cf x) K.zero := by
    refine close_mono K P ?_ hax
    show P.nn (sub K (K.add a (K.add (Ak K P F k) e)) a)
    rw [show sub K (K.add a (K.add (Ak K P F k) e)) a = K.add (Ak K P F k) e by unfold sub; lib_ring]; exact hAe
  have c2 : Close K P (K.add a (K.add (Ak K P F k) e)) (Cf (xs K P F sgn k)) K.zero := by
    refine close_mono K P ?_ (cf_xs_small K P F h10 sgn sgn_t sgn_f Cf hC k e he)
    show P.nn (sub K (K.add a (K.add (Ak K P F k) e)) (K.add (Ak K P F k) e))
    rw [show sub K (K.add a (K.add (Ak K P F k) e)) (K.add (Ak K P F k) e) = a by unfold sub; lib_ring]; exact ha
  cases hs : sgn (sub K (xs K P F sgn k) x) with
  | true =>
    have hle : le K P x (xs K P F sgn k) := sgn_t _ hs
    have t : le K P (M K P F (sub K (xs K P F sgn k) x)) _ :=
      zeros_close K P F h10 arch Cf Sf hC hS hx1 hle hk2 c1 c2 e he he1
    exact ⟨other_side K P F h10 hle t, t⟩
  | false =>
    have hle : le K P (xs K P F sgn k) x := by
      have t := sgn_f _ hs
      show P.nn (sub K x (xs K P F sgn k))
      rw [show sub K x (xs K P F sgn k) = K.neg (sub K (xs K P F sgn k) x) by unfold sub; lib_ring]; exact t
    have t : le K P (M K P F (sub K x (xs K P F sgn k))) _ :=
      zeros_close K P F h10 arch Cf Sf hC hS hk1 hle hx2 c2 c1 e he he1
    exact ⟨t, other_side K P F h10 hle t⟩

end LibHalfPiUniq

#print axioms LibHalfPiUniq.ak_nn
#print axioms LibHalfPiUniq.m_nn
#print axioms LibHalfPiUniq.m_neg
#print axioms LibHalfPiUniq.other_side
#print axioms LibHalfPiUniq.zero_near
