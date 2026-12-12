/-
  lib/CsSnCauchy2.lean — T46 shared library: the cosine and sine partial sums are Cauchy on |x| ≤ 2
  (Archimedean ordered field, 1 ≠ 0; S16 = 16, h = 1/2).
    s16_nn                  16 ≥ 0
    geom16_cauchy           0 ≤ u_k ≤ 16 h^k ⇒ the partial sums of u are Cauchy
    cs_cauchy2, sn_cauchy2  |x| ≤ 2 ⇒ (cs x n)_n, (sn x n)_n are Cauchy
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EtBound2
import lib.CsSnCauchy

namespace LibCsSnCauchy2
open DetChain LibRing LibCS LibGron LibCauchy LibIVTRoot LibExpCauchy LibSConvPoly LibExpBound LibLeibnizTest
  LibSinCosSeries LibSeriesComp LibCsSnCauchy LibEtBound2

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

theorem s16_nn : P.nn (S16 K) :=
  P.nn_mul _ _ (P.nn_mul _ _ (LibGeomCauchy.nn_two K P) (LibGeomCauchy.nn_two K P))
    (P.nn_mul _ _ (LibGeomCauchy.nn_two K P) (LibGeomCauchy.nn_two K P))

include h10 in
theorem geom16_cauchy (arch : ∀ x, ∃ n, le K P x (castN K n)) (u : Nat → R) (hu : ∀ k, P.nn (u k))
    (hb : ∀ k, le K P (u k) (K.mul (S16 K) (LibGeomCauchy.pw K (hv K P F) k))) : Cauchy K P (fsum K u) :=
  LibGeomCauchy.geom_cauchy K P F arch (fsum K u) (S16 K) (hv K P F) (s16_nn K P) (hv_nn K P F h10)
    (hv_two K P F h10) (fun i => by
      apply close_of_sub K P
      show Close K P _ (sub K (K.add (fsum K u i) (u i)) (fsum K u i)) K.zero
      rw [show sub K (K.add (fsum K u i) (u i)) (fsum K u i) = u i by unfold sub; lib_ring]
      exact nn_close K P (hu i) (hb i))

include h10 in
theorem pw_sub_le (j k : Nat) :
    le K P (K.mul (S16 K) (LibGeomCauchy.pw K (hv K P F) (k + j))) (K.mul (S16 K) (LibGeomCauchy.pw K (hv K P F) k)) :=
  le_mul_left K P (s16_nn K P) (pw_shift_le K P F h10 k j)

include h10 in
/-- **The cosine partial sums are Cauchy on |x| ≤ 2.** -/
theorem cs_cauchy2 (arch : ∀ x, ∃ n, le K P x (castN K n)) {x : R} (hx : Close K P (two K) x K.zero) :
    Cauchy K P (cs K P F x) :=
  comp_cauchy K P F _ (fun k => K.mul (S16 K) (LibGeomCauchy.pw K (hv K P F) (2 * k)))
    (fun k => sgn_close K P (et_bound2 K P F h10 hx (2 * k)) k)
    (geom16_cauchy K P F h10 arch _ (fun k => P.nn_mul _ _ (s16_nn K P) (LibGeomCauchy.pw_nn K P (hv_nn K P F h10) (2 * k)))
      (fun k => by
        have t := pw_sub_le K P F h10 k k
        rw [show k + k = 2 * k by lib_nat] at t
        exact t))

include h10 in
/-- **The sine partial sums are Cauchy on |x| ≤ 2.** -/
theorem sn_cauchy2 (arch : ∀ x, ∃ n, le K P x (castN K n)) {x : R} (hx : Close K P (two K) x K.zero) :
    Cauchy K P (sn K P F x) :=
  comp_cauchy K P F _ (fun k => K.mul (S16 K) (LibGeomCauchy.pw K (hv K P F) (2 * k + 1)))
    (fun k => sgn_close K P (et_bound2 K P F h10 hx (2 * k + 1)) k)
    (geom16_cauchy K P F h10 arch _ (fun k => P.nn_mul _ _ (s16_nn K P) (LibGeomCauchy.pw_nn K P (hv_nn K P F h10) (2 * k + 1)))
      (fun k => by
        have t := pw_sub_le K P F h10 (k + 1) k
        rw [show k + (k + 1) = 2 * k + 1 by lib_nat] at t
        exact t))

end LibCsSnCauchy2

#print axioms LibCsSnCauchy2.s16_nn
#print axioms LibCsSnCauchy2.geom16_cauchy
#print axioms LibCsSnCauchy2.pw_sub_le
#print axioms LibCsSnCauchy2.cs_cauchy2
#print axioms LibCsSnCauchy2.sn_cauchy2
