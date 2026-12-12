/-
  lib/CsSnCauchy.lean — T46 shared library: the cosine and sine partial sums are Cauchy on |x| ≤ 1
  (Archimedean ordered field, 1 ≠ 0).
    cb_even_le, cb_odd_le   c_{2k}, c_{2k+1} ≤ 2 (1/2)^k   (c = ExpBound.cb: 1, 1, 1/2, 1/4, …)
    nn_close                0 ≤ a ≤ b ⇒ |a| ≤ b
    sub_cauchy              0 ≤ u_k ≤ 2 (1/2)^k ⇒ the partial sums of u are Cauchy
    cs_cauchy, sn_cauchy    |x| ≤ 1 ⇒ (cs x n)_n, (sn x n)_n are Cauchy
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SinCosSeries
import lib.SeriesComp

namespace LibCsSnCauchy
open DetChain LibRing LibCS LibGron LibCauchy LibIVTRoot LibExpCauchy LibSConvPoly LibExpBound LibLeibnizTest
  LibSinCosSeries LibSeriesComp

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

theorem nn_close {a b : R} (ha : P.nn a) (hab : le K P a b) : Close K P b a K.zero := by
  constructor
  · show P.nn (sub K b (sub K a K.zero))
    rw [show sub K b (sub K a K.zero) = sub K b a by unfold sub; lib_ring]; exact hab
  · show P.nn (sub K b (sub K K.zero a))
    have t := P.nn_add _ _ (P.nn_add _ _ hab ha) ha
    rw [show K.add (K.add (sub K b a) a) a = sub K b (sub K K.zero a) by unfold sub; lib_ring] at t
    exact t

include h10 in
theorem two_pw_succ (k : Nat) :
    K.mul (two K) (LibGeomCauchy.pw K (hv K P F) (k + 1)) = LibGeomCauchy.pw K (hv K P F) k := by
  have e := hv_two K P F h10
  show K.mul (two K) (K.mul (LibGeomCauchy.pw K (hv K P F) k) (hv K P F)) = _
  lib_lc K [e] [LibGeomCauchy.pw K (hv K P F) k]

include h10 in
theorem pw_le_two (k : Nat) : le K P (LibGeomCauchy.pw K (hv K P F) k) (K.mul (two K) (LibGeomCauchy.pw K (hv K P F) k)) := by
  show P.nn (sub K (K.mul (two K) (LibGeomCauchy.pw K (hv K P F) k)) (LibGeomCauchy.pw K (hv K P F) k))
  rw [show sub K (K.mul (two K) (LibGeomCauchy.pw K (hv K P F) k)) (LibGeomCauchy.pw K (hv K P F) k)
    = LibGeomCauchy.pw K (hv K P F) k by unfold two; unfold sub; lib_ring]
  exact LibGeomCauchy.pw_nn K P (hv_nn K P F h10) k

include h10 in
theorem pw_shift_le (k j : Nat) : le K P (LibGeomCauchy.pw K (hv K P F) (k + j)) (LibGeomCauchy.pw K (hv K P F) k) := by
  have t := pw_mono K P F h10 K.one (LibOF.nn_one K P) k j
  rw [show K.mul K.one (LibGeomCauchy.pw K (hv K P F) (k + j)) = LibGeomCauchy.pw K (hv K P F) (k + j) by lib_ring,
    show K.mul K.one (LibGeomCauchy.pw K (hv K P F) k) = LibGeomCauchy.pw K (hv K P F) k by lib_ring] at t
  exact t

include h10 in
theorem cb_even_le : ∀ k, le K P (cb K P F (2 * k)) (K.mul (two K) (LibGeomCauchy.pw K (hv K P F) k))
  | 0 => by
    show P.nn (sub K (K.mul (two K) K.one) K.one)
    rw [show sub K (K.mul (two K) K.one) K.one = K.one by unfold two; unfold sub; lib_ring]
    exact LibOF.nn_one K P
  | k + 1 => by
    show le K P (LibGeomCauchy.pw K (hv K P F) (2 * k + 1)) _
    rw [two_pw_succ K P F h10 k, show 2 * k + 1 = k + (k + 1) by lib_nat]
    exact pw_shift_le K P F h10 k (k + 1)

include h10 in
theorem cb_odd_le (k : Nat) : le K P (cb K P F (2 * k + 1)) (K.mul (two K) (LibGeomCauchy.pw K (hv K P F) k)) := by
  show le K P (LibGeomCauchy.pw K (hv K P F) (2 * k)) _
  rw [show 2 * k = k + k by lib_nat]
  exact le_trans K P (pw_shift_le K P F h10 k k) (pw_le_two K P F h10 k)

include h10 in
theorem sub_cauchy (arch : ∀ x, ∃ n, le K P x (castN K n)) (u : Nat → R) (hu : ∀ k, P.nn (u k))
    (hb : ∀ k, le K P (u k) (K.mul (two K) (LibGeomCauchy.pw K (hv K P F) k))) : Cauchy K P (fsum K u) :=
  LibGeomCauchy.geom_cauchy K P F arch (fsum K u) (two K) (hv K P F) (LibGeomCauchy.nn_two K P) (hv_nn K P F h10)
    (hv_two K P F h10) (fun i => by
      apply close_of_sub K P
      show Close K P _ (sub K (K.add (fsum K u i) (u i)) (fsum K u i)) K.zero
      rw [show sub K (K.add (fsum K u i) (u i)) (fsum K u i) = u i by unfold sub; lib_ring]
      exact nn_close K P (hu i) (hb i))

include h10 in
/-- **The cosine partial sums are Cauchy on |x| ≤ 1.** -/
theorem cs_cauchy (arch : ∀ x, ∃ n, le K P x (castN K n)) {x : R} (hx : Close K P K.one x K.zero) :
    Cauchy K P (cs K P F x) :=
  comp_cauchy K P F _ (fun k => cb K P F (2 * k)) (fun k => sgn_close K P (et_x_bound K P F h10 hx (2 * k)) k)
    (sub_cauchy K P F h10 arch _ (fun k => cb_nn K P F h10 (2 * k)) (cb_even_le K P F h10))

include h10 in
/-- **The sine partial sums are Cauchy on |x| ≤ 1.** -/
theorem sn_cauchy (arch : ∀ x, ∃ n, le K P x (castN K n)) {x : R} (hx : Close K P K.one x K.zero) :
    Cauchy K P (sn K P F x) :=
  comp_cauchy K P F _ (fun k => cb K P F (2 * k + 1)) (fun k => sgn_close K P (et_x_bound K P F h10 hx (2 * k + 1)) k)
    (sub_cauchy K P F h10 arch _ (fun k => cb_nn K P F h10 (2 * k + 1)) (cb_odd_le K P F h10))

end LibCsSnCauchy

#print axioms LibCsSnCauchy.nn_close
#print axioms LibCsSnCauchy.two_pw_succ
#print axioms LibCsSnCauchy.pw_le_two
#print axioms LibCsSnCauchy.pw_shift_le
#print axioms LibCsSnCauchy.cb_even_le
#print axioms LibCsSnCauchy.cb_odd_le
#print axioms LibCsSnCauchy.sub_cauchy
#print axioms LibCsSnCauchy.cs_cauchy
#print axioms LibCsSnCauchy.sn_cauchy
