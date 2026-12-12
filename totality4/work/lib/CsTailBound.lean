/-
  lib/CsTailBound.lean — T46 shared library: explicit tail bounds for the cosine on |x| ≤ 2
  (Archimedean ordered field, 1 ≠ 0; S16 = 16, h = 1/2).
    fsum_shift              Σ_{k<N+j} a_k = Σ_{k<N} a_k + Σ_{k<j} a_{N+k}
    term_tail               |(−1)^{N+k} x^{2(N+k)}/(2(N+k))!| ≤ 16 h^N h^k
    cs_tail                 |cs x (N + j) − cs x N| ≤ 16 h^N · 2
    cs_lim_tail             cs x n → C ⇒ |C − cs x N| ≤ 32 h^N + e
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CsSnLip2
import lib.SConvSubseq
import lib.CsSnLim

namespace LibCsTailBound
open DetChain LibRing LibCS LibGron LibCauchy LibIVTRoot LibMetricTop LibSeqCont LibExpCauchy LibSConvPoly LibExpBound
  LibLeibnizTest LibSinCosSeries LibCsSnCauchy LibEtBound2 LibCsSnCauchy2 LibCsSnLip2 LibCsSnLim LibExpLimNearOne

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

theorem fsum_shift (a : Nat → R) (N : Nat) : ∀ j, fsum K a (N + j) = K.add (fsum K a N) (fsum K (fun k => a (N + k)) j)
  | 0 => by show fsum K a N = K.add (fsum K a N) K.zero; lib_ring
  | j + 1 => by
    show K.add (fsum K a (N + j)) (a (N + j)) = K.add (fsum K a N) (K.add (fsum K (fun k => a (N + k)) j) (a (N + j)))
    rw [fsum_shift a N j]; lib_ring

include h10 in
theorem term_tail {x : R} (hx : Close K P (two K) x K.zero) (N k : Nat) :
    Close K P (K.mul (K.mul (S16 K) (LibGeomCauchy.pw K (hv K P F) N)) (LibGeomCauchy.pw K (hv K P F) k))
      (K.mul (sgn K (N + k)) (et K P F x (2 * (N + k)))) K.zero := by
  have t := le_mul_left K P (s16_nn K P) (pw_shift_le K P F h10 (N + k) (N + k))
  rw [show N + k + (N + k) = 2 * (N + k) by lib_nat, LibTailGeom.pw_add K (hv K P F) N k,
    show K.mul (S16 K) (K.mul (LibGeomCauchy.pw K (hv K P F) N) (LibGeomCauchy.pw K (hv K P F) k))
      = K.mul (K.mul (S16 K) (LibGeomCauchy.pw K (hv K P F) N)) (LibGeomCauchy.pw K (hv K P F) k) by lib_ring] at t
  exact sgn_close K P (close_mono K P t (et_bound2 K P F h10 hx (2 * (N + k)))) (N + k)

include h10 in
/-- **Tail bound for the cosine partial sums on |x| ≤ 2.** -/
theorem cs_tail {x : R} (hx : Close K P (two K) x K.zero) (N j : Nat) :
    Close K P (K.mul (K.mul (S16 K) (LibGeomCauchy.pw K (hv K P F) N)) (two K)) (cs K P F x (N + j)) (cs K P F x N) := by
  have s := LibSinCosSeries.fsum_close K P (fun k => K.mul (sgn K (N + k)) (et K P F x (2 * (N + k))))
    (fun k => K.mul (K.mul (S16 K) (LibGeomCauchy.pw K (hv K P F) N)) (LibGeomCauchy.pw K (hv K P F) k))
    (fun k => term_tail K P F h10 hx N k) j
  rw [LibSeriesLin.fsum_smul K _ _ j, LibGeomSumLim.geom_sum_half K P F h10 j] at s
  have hc : P.nn (K.mul (S16 K) (LibGeomCauchy.pw K (hv K P F) N)) :=
    P.nn_mul _ _ (s16_nn K P) (LibGeomCauchy.pw_nn K P (hv_nn K P F h10) N)
  have le2 : le K P (K.mul (K.mul (S16 K) (LibGeomCauchy.pw K (hv K P F) N))
      (sub K (two K) (K.mul (two K) (LibGeomCauchy.pw K (hv K P F) j)))) (K.mul (K.mul (S16 K) (LibGeomCauchy.pw K (hv K P F) N)) (two K)) := by
    show P.nn (sub K _ _)
    rw [show sub K (K.mul (K.mul (S16 K) (LibGeomCauchy.pw K (hv K P F) N)) (two K))
        (K.mul (K.mul (S16 K) (LibGeomCauchy.pw K (hv K P F) N)) (sub K (two K) (K.mul (two K) (LibGeomCauchy.pw K (hv K P F) j))))
      = K.mul (K.mul (S16 K) (LibGeomCauchy.pw K (hv K P F) N)) (K.mul (two K) (LibGeomCauchy.pw K (hv K P F) j)) by unfold sub; lib_ring]
    exact P.nn_mul _ _ hc (P.nn_mul _ _ (LibGeomCauchy.nn_two K P) (LibGeomCauchy.pw_nn K P (hv_nn K P F h10) j))
  apply close_of_sub K P
  show Close K P _ (sub K (fsum K (fun k => K.mul (sgn K k) (et K P F x (2 * k))) (N + j))
    (fsum K (fun k => K.mul (sgn K k) (et K P F x (2 * k))) N)) K.zero
  rw [fsum_shift K _ N j, show ∀ A B : R, sub K (K.add A B) A = B from fun A B => by unfold sub; lib_ring]
  exact close_mono K P le2 s

include h10 in
/-- **|C(x) − c_N(x)| ≤ 32 (1/2)^N** on |x| ≤ 2 (up to e). -/
theorem cs_lim_tail {x C : R} (hx : Close K P (two K) x K.zero) (hC : SConv K P (kSp K P) (cs K P F x) C) (N : Nat) :
    ∀ e, PosE K P e → Close K P (K.add (K.mul (K.mul (S16 K) (LibGeomCauchy.pw K (hv K P F) N)) (two K)) e) C (cs K P F x N) :=
  lim_close K P F (a := fun n => cs K P F x (n + N)) (b := fun _ => cs K P F x N)
    (fun n => by have t := cs_tail K P F h10 hx N n; rw [Nat.add_comm N n] at t; exact t)
    (LibSConvSubseq.sconv_shift K P (kSp K P) N hC) (sconv_const K P _)

end LibCsTailBound

#print axioms LibCsTailBound.fsum_shift
#print axioms LibCsTailBound.term_tail
#print axioms LibCsTailBound.cs_tail
#print axioms LibCsTailBound.cs_lim_tail
