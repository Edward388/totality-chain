/-
  lib/CsSnUnitBound.lean — T46 shared library: the cosine and sine limits are bounded by 1 on |x| ≤ 1, up to any e > 0
  (Archimedean ordered field, 1 ≠ 0).
    sq_bound                C² + S² ≤ 1 + e ⇒ |C| ≤ 1 + e   (2 (1 + e ∓ C) = (C ∓ 1)² + S² + (1 + e − C² − S²) + e)
    cs_lim_abs, sn_lim_abs  |C|, |S| ≤ 1 + e
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CsSnPythag

namespace LibCsSnUnitBound
open DetChain LibRing LibCS LibGron LibCauchy LibMetricTop LibSeqCont LibSinCosSeries LibCsSnPythag

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

include F h10 in
theorem sq_bound {C S e : R} (he : P.nn e) (h : le K P (sub K (K.add (K.mul C C) (K.mul S S)) K.one) e) :
    Close K P (K.add K.one e) C K.zero := by
  constructor
  · show P.nn (sub K (K.add K.one e) (sub K C K.zero))
    apply LibCauchy.nn_of_two K P F h10
    have t := P.nn_add _ _ (P.nn_add _ _ (P.nn_add _ _ (P.nn_sq (sub K C K.one)) (P.nn_sq S)) h) he
    rw [show K.add (K.add (K.add (K.mul (sub K C K.one) (sub K C K.one)) (K.mul S S))
        (sub K e (sub K (K.add (K.mul C C) (K.mul S S)) K.one))) e
      = K.add (sub K (K.add K.one e) (sub K C K.zero)) (sub K (K.add K.one e) (sub K C K.zero)) by unfold sub; lib_ring] at t
    exact t
  · show P.nn (sub K (K.add K.one e) (sub K K.zero C))
    apply LibCauchy.nn_of_two K P F h10
    have t := P.nn_add _ _ (P.nn_add _ _ (P.nn_add _ _ (P.nn_sq (K.add C K.one)) (P.nn_sq S)) h) he
    rw [show K.add (K.add (K.add (K.mul (K.add C K.one) (K.add C K.one)) (K.mul S S))
        (sub K e (sub K (K.add (K.mul C C) (K.mul S S)) K.one))) e
      = K.add (sub K (K.add K.one e) (sub K K.zero C)) (sub K (K.add K.one e) (sub K K.zero C)) by unfold sub; lib_ring] at t
    exact t

include h10 in
/-- **|cos x| ≤ 1** on |x| ≤ 1 (up to e). -/
theorem cs_lim_abs (arch : ∀ x, ∃ n, le K P x (castN K n)) {x C S : R} (hx : Close K P K.one x K.zero)
    (hC : SConv K P (kSp K P) (cs K P F x) C) (hS : SConv K P (kSp K P) (sn K P F x) S) :
    ∀ e, PosE K P e → Close K P (K.add K.one e) C K.zero := fun e he =>
  sq_bound K P F h10 he.1 (cs_sn_pythag K P F h10 arch hx hC hS e he).1

include h10 in
/-- **|sin x| ≤ 1** on |x| ≤ 1 (up to e). -/
theorem sn_lim_abs (arch : ∀ x, ∃ n, le K P x (castN K n)) {x C S : R} (hx : Close K P K.one x K.zero)
    (hC : SConv K P (kSp K P) (cs K P F x) C) (hS : SConv K P (kSp K P) (sn K P F x) S) :
    ∀ e, PosE K P e → Close K P (K.add K.one e) S K.zero := fun e he => by
  have h := (cs_sn_pythag K P F h10 arch hx hC hS e he).1
  rw [show sub K (K.add (K.mul C C) (K.mul S S)) K.one = sub K (K.add (K.mul S S) (K.mul C C)) K.one by unfold sub; lib_ring] at h
  exact sq_bound K P F h10 he.1 h

end LibCsSnUnitBound

#print axioms LibCsSnUnitBound.sq_bound
#print axioms LibCsSnUnitBound.cs_lim_abs
#print axioms LibCsSnUnitBound.sn_lim_abs
