/-
  lib/HalfPiSeq.lean — T46 shared library: an explicit sequence of approximate zeros of the cosine in [1, 2]
  (ordered field with a sign test, 1 ≠ 0). x_k = left bisection endpoint after k steps for the partial sum c_{k+2}.
    fk, xs, ys              the polynomial −c_{k+2}, the left and right bisection endpoints at depth k
    fa_nn, fb_nn            c_{k+2}(1) ≥ 0, c_{k+2}(2) ≤ 0
    xs_in                   1 ≤ x_k ≤ y_k ≤ 2
    xs_gap                  y_k − x_k = (1/2)^k
    cs_xs_small             |c_{k+2}(x_k)| ≤ 32 (1/2)^k
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CsRootApprox

namespace LibHalfPiSeq
open DetChain LibRing LibCS LibGron LibCauchy LibIVTRoot LibIVTBound LibExpCauchy LibSConvPoly
  LibExpBound LibSinCosSeries LibCsSnCauchy LibEtBound2 LibCsSnCauchy2 LibCsSnLip2 LibCsPolyRoot LibCsPartialTwo LibCsRootApprox

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)
  (sgn : R → Bool) (sgn_t : ∀ x, sgn x = true → P.nn x) (sgn_f : ∀ x, sgn x = false → P.nn (K.neg x))

/-- The polynomial −c_{k+2}. -/
def fk (k : Nat) : List R := LibPoly.mulC K (K.neg K.one) (csL K P F (k + 2))

/-- Left and right bisection endpoints at depth k. -/
def xs (k : Nat) : R := (st K P F sgn (fk K P F k) K.one (two K) k).1
def ys (k : Nat) : R := (st K P F sgn (fk K P F k) K.one (two K) k).2

include h10 in
theorem fa_nn (k : Nat) : P.nn (K.neg (LibPoly.ev K (fk K P F k) K.one)) := by
  unfold fk
  rw [LibPoly.ev_mulC, ev_csL, show K.neg (K.mul (K.neg K.one) (cs K P F K.one (k + 2))) = cs K P F K.one (k + 2) by lib_ring]
  exact cs_one_nn K P F h10 (k + 1)

include h10 in
theorem fb_nn (k : Nat) : P.nn (LibPoly.ev K (fk K P F k) (two K)) := by
  unfold fk
  rw [LibPoly.ev_mulC, ev_csL]
  have q := P.nn_add _ _ (cs_partial_two K P F h10 k) (P.nn_mul _ _ (hv_nn K P F h10) (hv_nn K P F h10))
  rw [show K.add (sub K (K.neg (K.mul (hv K P F) (hv K P F))) (cs K P F (two K) (k + 2))) (K.mul (hv K P F) (hv K P F))
    = K.mul (K.neg K.one) (cs K P F (two K) (k + 2)) by unfold sub; lib_ring] at q
  exact q

theorem one_le_two : le K P K.one (two K) := by
  show P.nn (sub K (two K) K.one); rw [show sub K (two K) K.one = K.one by unfold two sub; lib_ring]; exact LibOF.nn_one K P

include h10 in
theorem xs_in (k : Nat) :
    le K P K.one (xs K P F sgn k) ∧ le K P (xs K P F sgn k) (ys K P F sgn k) ∧ le K P (ys K P F sgn k) (two K) :=
  st_in K P F h10 sgn (fk K P F k) K.one (two K) (one_le_two K P) k

include h10 sgn_t sgn_f in
theorem xs_gap (k : Nat) : sub K (ys K P F sgn k) (xs K P F sgn k) = LibGeomCauchy.pw K (hv K P F) k := by
  have t := (st_inv K P F h10 sgn sgn_t sgn_f (fk K P F k) K.one (two K) (fa_nn K P F h10 k) (fb_nn K P F h10 k) k).2.2
  unfold xs ys; rw [t]
  unfold two sub; lib_ring

include h10 sgn_t sgn_f in
/-- **|c_{k+2}(x_k)| ≤ 32 (1/2)^k.** -/
theorem cs_xs_small (k : Nat) :
    Close K P (K.mul (K.mul (LibGeomCauchy.pw K (hv K P F) k) (S16 K)) (two K)) (cs K P F (xs K P F sgn k) (k + 2)) K.zero := by
  have inv := st_inv K P F h10 sgn sgn_t sgn_f (fk K P F k) K.one (two K) (fa_nn K P F h10 k) (fb_nn K P F h10 k) k
  have ga : P.nn (cs K P F (xs K P F sgn k) (k + 2)) := by
    have t : P.nn (K.neg (K.mul (K.neg K.one) (cs K P F (xs K P F sgn k) (k + 2)))) := by
      have t0 := inv.1
      unfold fk at t0; rw [LibPoly.ev_mulC, ev_csL] at t0; exact t0
    rw [show K.neg (K.mul (K.neg K.one) (cs K P F (xs K P F sgn k) (k + 2))) = cs K P F (xs K P F sgn k) (k + 2) by lib_ring] at t
    exact t
  have gb : P.nn (K.neg (cs K P F (ys K P F sgn k) (k + 2))) := by
    have t : P.nn (K.mul (K.neg K.one) (cs K P F (ys K P F sgn k) (k + 2))) := by
      have t0 := inv.2.1
      unfold fk at t0; rw [LibPoly.ev_mulC, ev_csL] at t0; exact t0
    rw [show K.mul (K.neg K.one) (cs K P F (ys K P F sgn k) (k + 2)) = K.neg (cs K P F (ys K P F sgn k) (k + 2)) by lib_ring] at t
    exact t
  have hin := xs_in K P F h10 sgn k
  have gap := xs_gap K P F h10 sgn sgn_t sgn_f k
  have pn := LibGeomCauchy.pw_nn K P (hv_nn K P F h10) k
  have hd : Close K P (LibGeomCauchy.pw K (hv K P F) k) (xs K P F sgn k) (ys K P F sgn k) := by
    constructor
    · show P.nn (sub K (LibGeomCauchy.pw K (hv K P F) k) (sub K (xs K P F sgn k) (ys K P F sgn k)))
      rw [← gap, show sub K (sub K (ys K P F sgn k) (xs K P F sgn k)) (sub K (xs K P F sgn k) (ys K P F sgn k))
        = K.add (sub K (ys K P F sgn k) (xs K P F sgn k)) (sub K (ys K P F sgn k) (xs K P F sgn k)) by unfold sub; lib_ring]
      exact P.nn_add _ _ hin.2.1 hin.2.1
    · show P.nn (sub K (LibGeomCauchy.pw K (hv K P F) k) (sub K (ys K P F sgn k) (xs K P F sgn k)))
      rw [← gap, show sub K (sub K (ys K P F sgn k) (xs K P F sgn k)) (sub K (ys K P F sgn k) (xs K P F sgn k)) = K.zero by
        unfold sub; lib_ring]
      exact P.nn_zero
  have lip := cs_lip2 K P F h10 (close_two K P hin.1 (le_trans K P hin.2.1 hin.2.2))
    (close_two K P (le_trans K P hin.1 hin.2.1) hin.2.2) hd (k + 2)
  exact LibCsSnCauchy.nn_close K P ga (by
    have t := P.nn_add _ _ lip.1 gb
    show P.nn (sub K (K.mul (K.mul (LibGeomCauchy.pw K (hv K P F) k) (S16 K)) (two K)) (cs K P F (xs K P F sgn k) (k + 2)))
    rw [show K.add (sub K (K.mul (K.mul (LibGeomCauchy.pw K (hv K P F) k) (S16 K)) (two K))
        (sub K (cs K P F (xs K P F sgn k) (k + 2)) (cs K P F (ys K P F sgn k) (k + 2)))) (K.neg (cs K P F (ys K P F sgn k) (k + 2)))
      = sub K (K.mul (K.mul (LibGeomCauchy.pw K (hv K P F) k) (S16 K)) (two K)) (cs K P F (xs K P F sgn k) (k + 2)) by
      unfold sub; lib_ring] at t
    exact t)

end LibHalfPiSeq

#print axioms LibHalfPiSeq.fa_nn
#print axioms LibHalfPiSeq.fb_nn
#print axioms LibHalfPiSeq.one_le_two
#print axioms LibHalfPiSeq.xs_in
#print axioms LibHalfPiSeq.xs_gap
#print axioms LibHalfPiSeq.cs_xs_small
