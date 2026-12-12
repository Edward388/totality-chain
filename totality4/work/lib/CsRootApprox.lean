/-
  lib/CsRootApprox.lean — T46 shared library: the cosine has approximate zeros in [1, 2] to any precision
  (Archimedean ordered field with a sign test, 1 ≠ 0). Given the limit function Cf of the cosine series on [1, 2]:
    close_two               1 ≤ x ≤ 2 ⇒ |x| ≤ 2
    cs_approx_zero          ∀ e > 0, ∃ x ∈ [1, 2], |Cf x| ≤ e
  Proof: a root r of the partial sum c_N (IVTBound, bisection on [1, 2]) and the tail bound |Cf − c_N| ≤ 32 h^N (CsTailBound).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CsTailBound
import lib.IVTBound
import lib.CsPolyRoot

namespace LibCsRootApprox
open DetChain LibRing LibCS LibGron LibCauchy LibMetricTop LibSeqCont LibIVTRoot LibIVTBound LibExpCauchy LibSConvPoly
  LibExpBound LibSinCosSeries LibCsSnCauchy LibEtBound2 LibCsSnCauchy2 LibCsTailBound LibCsPolyRoot LibCsPartialTwo

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

theorem close_two {x : R} (h1 : le K P K.one x) (h2 : le K P x (two K)) : Close K P (two K) x K.zero := by
  constructor
  · show P.nn (sub K (two K) (sub K x K.zero))
    rw [show sub K (two K) (sub K x K.zero) = sub K (two K) x by unfold sub; lib_ring]; exact h2
  · show P.nn (sub K (two K) (sub K K.zero x))
    have t := P.nn_add _ _ (P.nn_add _ _ (P.nn_add _ _ h1 (LibOF.nn_one K P)) (LibOF.nn_one K P)) (LibOF.nn_one K P)
    rw [show K.add (K.add (K.add (sub K x K.one) K.one) K.one) K.one = sub K (two K) (sub K K.zero x) by unfold two sub; lib_ring] at t
    exact t

include h10 in
/-- **The cosine has approximate zeros in [1, 2].** -/
theorem cs_approx_zero (sgn' : R → Bool) (sgn_t : ∀ x, sgn' x = true → P.nn x) (sgn_f : ∀ x, sgn' x = false → P.nn (K.neg x))
    (arch : ∀ x, ∃ n, le K P x (castN K n)) (Cf : R → R)
    (hCf : ∀ x, le K P K.one x → le K P x (two K) → SConv K P (kSp K P) (cs K P F x) (Cf x)) :
    ∀ e, PosE K P e → ∃ x, le K P K.one x ∧ le K P x (two K) ∧ Close K P e (Cf x) K.zero := by
  intro e he
  have h1 := half_pos K P F he
  have hq := half_pos K P F h1
  have H1 := half_add K P F he
  have H2 := half_add K P F h1
  have hD : P.nn (K.mul (S16 K) (two K)) := P.nn_mul _ _ (s16_nn K P) (LibGeomCauchy.nn_two K P)
  obtain ⟨N0, hN0⟩ := pw_small K P F h10 arch _ hD hq
  have hab : P.nn (sub K (two K) K.one) := by
    rw [show sub K (two K) K.one = K.one by unfold two; unfold sub; lib_ring]; exact LibOF.nn_one K P
  have hfa : P.nn (K.neg (LibPoly.ev K (LibPoly.mulC K (K.neg K.one) (csL K P F (N0 + 2))) K.one)) := by
    rw [LibPoly.ev_mulC, ev_csL, show K.neg (K.mul (K.neg K.one) (cs K P F K.one (N0 + 2))) = cs K P F K.one (N0 + 2) by lib_ring]
    exact cs_one_nn K P F h10 (N0 + 1)
  have hfb : P.nn (LibPoly.ev K (LibPoly.mulC K (K.neg K.one) (csL K P F (N0 + 2))) (two K)) := by
    rw [LibPoly.ev_mulC, ev_csL]
    have q := P.nn_add _ _ (cs_partial_two K P F h10 N0) (P.nn_mul _ _ (hv_nn K P F h10) (hv_nn K P F h10))
    rw [show K.add (sub K (K.neg (K.mul (hv K P F) (hv K P F))) (cs K P F (two K) (N0 + 2))) (K.mul (hv K P F) (hv K P F))
      = K.mul (K.neg K.one) (cs K P F (two K) (N0 + 2)) by unfold sub; lib_ring] at q
    exact q
  obtain ⟨r, hr, hin⟩ := ivt_root_in K P F h10 sgn' sgn_t sgn_f _ arch K.one (two K) hab hfa hfb
  obtain ⟨M, hM⟩ := hr _ hq
  have cM := hM M (Nat.le_refl M)
  rw [LibCxPoly.ev_ofR] at cM
  have c0 : Close K P (half K P F (half K P F e)) (cs K P F (r.1 M) (N0 + 2)) K.zero := by
    have c1 : Close K P (half K P F (half K P F e)) (LibPoly.ev K (LibPoly.mulC K (K.neg K.one) (csL K P F (N0 + 2))) (r.1 M)) K.zero := cM
    rw [LibPoly.ev_mulC, ev_csL] at c1
    constructor
    · have t := c1.2
      show P.nn (sub K _ (sub K (cs K P F (r.1 M) (N0 + 2)) K.zero))
      have u : P.nn (sub K (half K P F (half K P F e)) (sub K K.zero (K.mul (K.neg K.one) (cs K P F (r.1 M) (N0 + 2))))) := t
      rw [show sub K (half K P F (half K P F e)) (sub K K.zero (K.mul (K.neg K.one) (cs K P F (r.1 M) (N0 + 2))))
        = sub K (half K P F (half K P F e)) (sub K (cs K P F (r.1 M) (N0 + 2)) K.zero) by unfold sub; lib_ring] at u
      exact u
    · have t := c1.1
      show P.nn (sub K _ (sub K K.zero (cs K P F (r.1 M) (N0 + 2))))
      have u : P.nn (sub K (half K P F (half K P F e)) (sub K (K.mul (K.neg K.one) (cs K P F (r.1 M) (N0 + 2))) K.zero)) := t
      rw [show sub K (half K P F (half K P F e)) (sub K (K.mul (K.neg K.one) (cs K P F (r.1 M) (N0 + 2))) K.zero)
        = sub K (half K P F (half K P F e)) (sub K K.zero (cs K P F (r.1 M) (N0 + 2))) by unfold sub; lib_ring] at u
      exact u
  have hx1 := (hin M).1
  have hx2 := (hin M).2
  have ct := cs_lim_tail K P F h10 (close_two K P hx1 hx2) (hCf _ hx1 hx2) (N0 + 2) _ hq
  have hB := hN0 (N0 + 2) (Nat.le_add_right N0 2)
  have c := close_tri K P ct c0
  refine ⟨r.1 M, hx1, hx2, close_mono K P ?_ c⟩
  have t := P.nn_add _ _ hB hq.1
  show P.nn (sub K e _)
  rw [show K.add (sub K (half K P F (half K P F e)) (K.mul (K.mul (S16 K) (two K)) (LibGeomCauchy.pw K (hv K P F) (N0 + 2))))
      (half K P F (half K P F e))
    = sub K e (K.add (K.add (K.mul (K.mul (S16 K) (LibGeomCauchy.pw K (hv K P F) (N0 + 2))) (two K)) (half K P F (half K P F e)))
      (half K P F (half K P F e))) by unfold sub; lib_lc K [H1, H2] [K.one, K.add K.one K.one]] at t
  exact t

end LibCsRootApprox

#print axioms LibCsRootApprox.close_two
#print axioms LibCsRootApprox.cs_approx_zero
