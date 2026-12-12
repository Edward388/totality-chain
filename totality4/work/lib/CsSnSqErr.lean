/-
  lib/CsSnSqErr.lean — T46 shared library: cos² + sin² = 1 for the partial sums up to 36 (1/2)^m
  (ordered field, 1 ≠ 0; p_k = (1/2)^k).
    cast_odd_pw_le          (2m + 1) p_{2m} ≤ 3 p_m
    u_close, v_close        |x| ≤ 1 ⇒ |u_k|, |v_k| ≤ 2 p_k
    cs_sn_sq_err            |x| ≤ 1 ⇒ |cs x (2m+1)² + sn x (2m+1)² − 1| ≤ 36 p_m
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CsSnSqPartial
import lib.ConvGeomBound

namespace LibCsSnSqErr
open DetChain LibRing LibCS LibGron LibCauchy LibIVTRoot LibConvAnti LibExpCauchy LibExpBound LibLeibnizTest
  LibSinCosSeries LibRowsTail LibTailGeom LibCsSnSqCoef LibCsSnSqPartial LibConvGeomBound LibCsSnCauchy

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

include h10 in
theorem cast_odd_pw_le (m : Nat) :
    le K P (K.mul (castN K (2 * m + 1)) (LibGeomCauchy.pw K (hv K P F) (2 * m)))
      (K.mul (K.add K.one (two K)) (LibGeomCauchy.pw K (hv K P F) m)) := by
  show P.nn (sub K _ (K.mul (K.add K.one (castN K (2 * m))) (LibGeomCauchy.pw K (hv K P F) (2 * m))))
  rw [castN_two_mul K m, show 2 * m = m + m by lib_nat, pw_add K _ m m]
  have hp := LibGeomCauchy.pw_nn K P (hv_nn K P F h10) m
  have t1 : le K P (LibGeomCauchy.pw K (hv K P F) m) K.one := by
    have t := pw_shift_le K P F h10 0 m
    rw [show 0 + m = m by lib_nat] at t
    exact t
  have t2 := cast_pw_le_one K P F h10 m
  have k := P.nn_mul _ _ hp (P.nn_add _ _ t1 (P.nn_add _ _ t2 t2))
  rw [show K.mul (LibGeomCauchy.pw K (hv K P F) m)
      (K.add (sub K K.one (LibGeomCauchy.pw K (hv K P F) m))
        (K.add (sub K K.one (K.mul (castN K m) (LibGeomCauchy.pw K (hv K P F) m)))
          (sub K K.one (K.mul (castN K m) (LibGeomCauchy.pw K (hv K P F) m)))))
    = sub K (K.mul (K.add K.one (two K)) (LibGeomCauchy.pw K (hv K P F) m))
        (K.mul (K.add K.one (K.mul (two K) (castN K m)))
          (K.mul (LibGeomCauchy.pw K (hv K P F) m) (LibGeomCauchy.pw K (hv K P F) m))) by
    unfold two; unfold sub; lib_ring] at k
  exact k

include h10 in
theorem u_close {x : R} (hx : Close K P K.one x K.zero) (k : Nat) :
    Close K P (K.mul (two K) (LibGeomCauchy.pw K (hv K P F) k)) (u K P F x k) K.zero :=
  close_mono K P (cb_even_le K P F h10 k) (sgn_close K P (et_x_bound K P F h10 hx (2 * k)) k)

include h10 in
theorem v_close {x : R} (hx : Close K P K.one x K.zero) (k : Nat) :
    Close K P (K.mul (two K) (LibGeomCauchy.pw K (hv K P F) k)) (v K P F x k) K.zero :=
  close_mono K P (cb_odd_le K P F h10 k) (sgn_close K P (et_x_bound K P F h10 hx (2 * k + 1)) k)

include h10 in
theorem tr_odd_le (m : Nat) :
    le K P (tr K (Bm K P F) (fun i => K.mul (two K) (LibGeomCauchy.pw K (hv K P F) i)) (2 * m + 1))
      (K.mul (K.mul (two K) (two K)) (K.mul (K.add K.one (two K)) (LibGeomCauchy.pw K (hv K P F) m))) := by
  apply le_trans K P (tr_geom K P F h10 (2 * m + 1) (two K) (LibGeomCauchy.nn_two K P))
  have q := hv_two K P F h10
  rw [show K.mul (K.mul (two K) (two K)) (K.mul (two K) (K.mul (castN K (2 * m + 1)) (LibGeomCauchy.pw K (hv K P F) (2 * m + 1))))
      = K.mul (K.mul (two K) (two K)) (K.mul (castN K (2 * m + 1)) (LibGeomCauchy.pw K (hv K P F) (2 * m))) by
    show _ = _
    have e : K.mul (two K) (K.mul (castN K (2 * m + 1)) (K.mul (LibGeomCauchy.pw K (hv K P F) (2 * m)) (hv K P F)))
        = K.mul (castN K (2 * m + 1)) (LibGeomCauchy.pw K (hv K P F) (2 * m)) := by
      lib_lc K [q] [K.mul (castN K (2 * m + 1)) (LibGeomCauchy.pw K (hv K P F) (2 * m))]
    show K.mul (K.mul (two K) (two K)) (K.mul (two K) (K.mul (castN K (2 * m + 1)) (K.mul (LibGeomCauchy.pw K (hv K P F) (2 * m)) (hv K P F)))) = _
    rw [e]]
  exact le_mul_left K P (P.nn_mul _ _ (LibGeomCauchy.nn_two K P) (LibGeomCauchy.nn_two K P)) (cast_odd_pw_le K P F h10 m)

include h10 in
/-- **cos² + sin² = 1 for the partial sums, error 36 (1/2)^m.** -/
theorem cs_sn_sq_err {x : R} (hx : Close K P K.one x K.zero) (m : Nat) :
    Close K P (K.mul (K.mul (K.mul (two K) (two K)) (K.add K.one (two K)))
        (K.mul (K.add K.one (two K)) (LibGeomCauchy.pw K (hv K P F) m)))
      (K.add (K.mul (cs K P F x (2 * m + 1)) (cs K P F x (2 * m + 1))) (K.mul (sn K P F x (2 * m + 1)) (sn K P F x (2 * m + 1))))
      K.one := by
  have c1 := close_mono K P (conv_geom_even K P F h10 (two K) (LibGeomCauchy.nn_two K P) m)
    (conv_close K P F h10 (v K P F x) (Bm K P F) (v_close K P F h10 hx) (2 * m) (v K P F x) _ (v_close K P F h10 hx))
  have c2 := close_mono K P (tr_odd_le K P F h10 m)
    (tr_bound K P F h10 (u K P F x) (Bm K P F) (u_close K P F h10 hx) (2 * m + 1) (u K P F x) _ (u_close K P F h10 hx))
  have c3 := close_mono K P (tr_odd_le K P F h10 m)
    (tr_bound K P F h10 (v K P F x) (Bm K P F) (v_close K P F h10 hx) (2 * m + 1) (v K P F x) _ (v_close K P F h10 hx))
  have c := close_add K P c1 (close_add K P c2 c3)
  apply close_of_sub K P
  rw [cs_sn_sq_partial K P F h10 x (2 * m)]
  rw [show sub K (K.add (K.add K.one (conv K (v K P F x) (v K P F x) (2 * m)))
      (K.add (tr K (u K P F x) (u K P F x) (2 * m + 1)) (tr K (v K P F x) (v K P F x) (2 * m + 1)))) K.one
    = K.add (conv K (v K P F x) (v K P F x) (2 * m))
      (K.add (tr K (u K P F x) (u K P F x) (2 * m + 1)) (tr K (v K P F x) (v K P F x) (2 * m + 1))) by unfold sub; lib_ring]
  rw [show K.add K.zero (K.add K.zero K.zero) = K.zero by lib_ring] at c
  rw [show K.mul (K.mul (K.mul (two K) (two K)) (K.add K.one (two K))) (K.mul (K.add K.one (two K)) (LibGeomCauchy.pw K (hv K P F) m))
    = K.add (K.mul (K.mul (two K) (two K)) (K.mul (K.add K.one (two K)) (LibGeomCauchy.pw K (hv K P F) m)))
      (K.add (K.mul (K.mul (two K) (two K)) (K.mul (K.add K.one (two K)) (LibGeomCauchy.pw K (hv K P F) m)))
        (K.mul (K.mul (two K) (two K)) (K.mul (K.add K.one (two K)) (LibGeomCauchy.pw K (hv K P F) m)))) by
    unfold two; lib_ring]
  exact c

end LibCsSnSqErr

#print axioms LibCsSnSqErr.cast_odd_pw_le
#print axioms LibCsSnSqErr.u_close
#print axioms LibCsSnSqErr.v_close
#print axioms LibCsSnSqErr.tr_odd_le
#print axioms LibCsSnSqErr.cs_sn_sq_err
