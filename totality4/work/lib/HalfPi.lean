/-
  lib/HalfPi.lean — T46 shared library: π/2 as a Cauchy real. The explicit approximate zeros x_k of the cosine
  (HalfPiSeq) form a Cauchy sequence, and |cos x_k| ≤ 64 (1/2)^k + e for the cosine limit function Cf
  (Archimedean ordered field with a sign test, 1 ≠ 0; Cf, Sf limit functions of the cosine on [0,2], the sine on [0,1]).
    Ak                      64 (1/2)^k, written (16 (1/2)^k)(2 + 2)
    cf_xs_small             |Cf x_k| ≤ A_k + e
    pw_pos, pw_le_one       (1/2)^n > 0, (1/2)^n ≤ 1
    q3_ge_h                 1/2 ≤ 3/4
    xs_dir                  j, k ≥ N1, x_j ≤ x_k ⇒ x_k − x_j ≤ ε
    xs_cauchy               (x_k) is Cauchy
    half_pi                 a Cauchy real r with every term in [1,2] and |Cf r_k| ≤ A_k + e
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HalfPiSeq
import lib.CsDecrFun
import lib.CsTailBound
import lib.ExpLimNeZero
import lib.SConvRecip

namespace LibHalfPi
open DetChain LibRing LibCS LibGron LibCauchy LibIVTRoot LibIVTBound LibExpCauchy LibSConvPoly LibMetricTop LibSeqCont
  LibExpBound LibSinCosSeries LibCsSnCauchy LibEtBound2 LibCsRootApprox LibHalfPiSeq LibCsDecr12 LibCsDecrFun LibCsTailBound

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)
  (sgn : R → Bool) (sgn_t : ∀ x, sgn x = true → P.nn x) (sgn_f : ∀ x, sgn x = false → P.nn (K.neg x))

/-- 64 (1/2)^k. -/
def Ak (k : Nat) : R := K.mul (K.mul (S16 K) (LibGeomCauchy.pw K (hv K P F) k)) (K.add (two K) (two K))

include h10 sgn_t sgn_f in
theorem cf_xs_small (Cf : R → R) (hC : ∀ x, P.nn x → le K P x (two K) → SConv K P (kSp K P) (cs K P F x) (Cf x))
    (k : Nat) : ∀ e, PosE K P e → Close K P (K.add (Ak K P F k) e) (Cf (xs K P F sgn k)) K.zero := fun e he => by
  have hin := xs_in K P F h10 sgn k
  have one0 := LibOF.nn_one K P
  have hx2 := le_trans K P hin.2.1 hin.2.2
  have t := cs_lim_tail K P F h10 (close_two K P hin.1 hx2) (hC _ (nn_of_le K P hin.1 one0) hx2) (k + 2) e he
  have c := close_tri K P t (cs_xs_small K P F h10 sgn sgn_t sgn_f k)
  refine close_mono K P ?_ c
  have s := pw_shift_le K P F h10 k 2
  have m := le_mul_left K P (P.nn_mul _ _ (LibCsSnCauchy2.s16_nn K P) (LibGeomCauchy.nn_two K P)) s
  show P.nn (sub K (K.add (Ak K P F k) e) (K.add (K.add (K.mul (K.mul (S16 K) (LibGeomCauchy.pw K (hv K P F) (k + 2))) (two K)) e)
    (K.mul (K.mul (LibGeomCauchy.pw K (hv K P F) k) (S16 K)) (two K))))
  rw [show sub K (K.add (Ak K P F k) e) (K.add (K.add (K.mul (K.mul (S16 K) (LibGeomCauchy.pw K (hv K P F) (k + 2))) (two K)) e)
      (K.mul (K.mul (LibGeomCauchy.pw K (hv K P F) k) (S16 K)) (two K)))
    = sub K (K.mul (K.mul (S16 K) (two K)) (LibGeomCauchy.pw K (hv K P F) k))
        (K.mul (K.mul (S16 K) (two K)) (LibGeomCauchy.pw K (hv K P F) (k + 2))) by unfold Ak sub; lib_ring]
  exact m

theorem pw_pos (hp : PosE K P (hv K P F)) : ∀ n, PosE K P (LibGeomCauchy.pw K (hv K P F) n)
  | 0 => ⟨LibOF.nn_one K P, fun z => hp.2 (by
      have q : K.mul (hv K P F) K.one = K.zero := by
        show K.mul (hv K P F) (LibGeomCauchy.pw K (hv K P F) 0) = K.zero; rw [z]; lib_ring
      rw [show K.mul (hv K P F) K.one = hv K P F by lib_ring] at q; exact q)⟩
  | n + 1 => LibSConvRecip.posE_mul K P F (pw_pos hp n) hp

include h10 in
theorem pw_le_one (n : Nat) : le K P (LibGeomCauchy.pw K (hv K P F) n) K.one := by
  have t := pw_shift_le K P F h10 0 n
  rw [Nat.zero_add] at t
  exact t

include h10 in
theorem q3_ge_h : le K P (hv K P F) (q3 K P F) := by
  have E := hv_two K P F h10
  show P.nn (sub K (q3 K P F) (hv K P F))
  rw [show sub K (q3 K P F) (hv K P F) = K.mul (hv K P F) (hv K P F) by
    unfold q3; unfold two at E; unfold sub; lib_lc K [E] [K.neg (K.add (hv K P F) K.one)]]
  exact P.nn_mul _ _ (hv_nn K P F h10) (hv_nn K P F h10)

include h10 sgn_t sgn_f in
theorem xs_dir (arch : ∀ x, ∃ n, le K P x (castN K n)) (Cf Sf : R → R)
    (hC : ∀ x, P.nn x → le K P x (two K) → SConv K P (kSp K P) (cs K P F x) (Cf x))
    (hS : ∀ x, P.nn x → le K P x K.one → SConv K P (kSp K P) (sn K P F x) (Sf x))
    {ε : R} (hε : PosE K P ε) {N1 N2 : Nat}
    (hN1 : le K P (K.mul (K.mul (two K) (K.mul (S16 K) (K.add (two K) (two K)))) (LibGeomCauchy.pw K (hv K P F) N1)) (half K P F (half K P F (K.mul (K.mul (K.mul (hv K P F) (hv K P F)) (K.mul (hv K P F) (hv K P F))) ε)))) (hN2 : le K P (K.mul (S16 K) (LibGeomCauchy.pw K (hv K P F) N2)) (half K P F (K.mul (K.mul (K.mul (hv K P F) (hv K P F)) (K.mul (hv K P F) (hv K P F))) ε)))
    {j k : Nat} (hj : N1 ≤ j) (hk : N1 ≤ k) (hjk : le K P (xs K P F sgn j) (xs K P F sgn k)) :
    le K P (sub K (xs K P F sgn k) (xs K P F sgn j)) ε := by
  have E := hv_two K P F h10
  have hp := LibExpLimNeZero.hv_pos K P F h10
  have hδ : PosE K P (K.mul (K.mul (K.mul (hv K P F) (hv K P F)) (K.mul (hv K P F) (hv K P F))) ε) := LibSConvRecip.posE_mul K P F
    (LibSConvRecip.posE_mul K P F (LibSConvRecip.posE_mul K P F hp hp) (LibSConvRecip.posE_mul K P F hp hp)) hε
  have hd1 := half_pos K P F hδ
  have hd2 := half_pos K P F hd1
  have hd3 := half_pos K P F hd2
  have H1 := half_add K P F hδ
  have H2 := half_add K P F hd1
  have H3 := half_add K P F hd2
  have mono : ∀ i, N1 ≤ i → le K P (K.add (Ak K P F i) (half K P F (half K P F (half K P F (K.mul (K.mul (K.mul (hv K P F) (hv K P F)) (K.mul (hv K P F) (hv K P F))) ε))))) (K.add (Ak K P F N1) (half K P F (half K P F (half K P F (K.mul (K.mul (K.mul (hv K P F) (hv K P F)) (K.mul (hv K P F) (hv K P F))) ε))))) := fun i hi => by
    obtain ⟨t, ht⟩ := Nat.le.dest hi
    have q := pw_shift_le K P F h10 N1 t
    rw [ht] at q
    show P.nn (sub K (K.add (Ak K P F N1) (half K P F (half K P F (half K P F (K.mul (K.mul (K.mul (hv K P F) (hv K P F)) (K.mul (hv K P F) (hv K P F))) ε))))) (K.add (Ak K P F i) (half K P F (half K P F (half K P F (K.mul (K.mul (K.mul (hv K P F) (hv K P F)) (K.mul (hv K P F) (hv K P F))) ε))))))
    rw [show sub K (K.add (Ak K P F N1) (half K P F (half K P F (half K P F (K.mul (K.mul (K.mul (hv K P F) (hv K P F)) (K.mul (hv K P F) (hv K P F))) ε))))) (K.add (Ak K P F i) (half K P F (half K P F (half K P F (K.mul (K.mul (K.mul (hv K P F) (hv K P F)) (K.mul (hv K P F) (hv K P F))) ε)))))
      = K.mul (K.mul (S16 K) (K.add (two K) (two K))) (sub K (LibGeomCauchy.pw K (hv K P F) N1) (LibGeomCauchy.pw K (hv K P F) i)) by unfold Ak sub; lib_ring]
    exact P.nn_mul _ _ (P.nn_mul _ _ (LibCsSnCauchy2.s16_nn K P) (P.nn_add _ _ (LibGeomCauchy.nn_two K P) (LibGeomCauchy.nn_two K P))) q
  have hax := close_mono K P (mono j hj) (cf_xs_small K P F h10 sgn sgn_t sgn_f Cf hC j _ hd3)
  have hay := close_mono K P (mono k hk) (cf_xs_small K P F h10 sgn sgn_t sgn_f Cf hC k _ hd3)
  have inj := xs_in K P F h10 sgn j
  have ink := xs_in K P F h10 sgn k
  have zc := zeros_close K P F h10 arch Cf Sf hC hS inj.1 hjk (le_trans K P ink.2.1 ink.2.2) hax hay _
    (pw_pos K P F hp N2) (pw_le_one K P F h10 N2)
  have hu : P.nn (K.mul (K.mul (hv K P F) (hv K P F)) (K.mul (sub K (xs K P F sgn k) (xs K P F sgn j)) (hv K P F))) := P.nn_mul _ _ (P.nn_mul _ _ (hv_nn K P F h10) (hv_nn K P F h10)) (P.nn_mul _ _ hjk (hv_nn K P F h10))
  have uq := le_mul_left K P hu (q3_ge_h K P F h10)
  have st1 := P.nn_add _ _ (P.nn_add _ _ (P.nn_add _ _ zc uq) hN1) hN2
  have s1 : P.nn (sub K (K.mul (K.mul (K.mul (hv K P F) (hv K P F)) (K.mul (hv K P F) (hv K P F))) ε) (K.mul (K.mul (K.mul (hv K P F) (hv K P F)) (K.mul (sub K (xs K P F sgn k) (xs K P F sgn j)) (hv K P F))) (hv K P F))) := by
    have eqA : K.add (K.add (K.add
        (sub K (K.add (K.add (K.add (Ak K P F N1) (half K P F (half K P F (half K P F (K.mul (K.mul (K.mul (hv K P F) (hv K P F)) (K.mul (hv K P F) (hv K P F))) ε))))) (K.add (Ak K P F N1) (half K P F (half K P F (half K P F (K.mul (K.mul (K.mul (hv K P F) (hv K P F)) (K.mul (hv K P F) (hv K P F))) ε)))))) (K.mul (S16 K) (LibGeomCauchy.pw K (hv K P F) N2)))
          (K.mul (K.mul (hv K P F) (hv K P F)) (K.mul (K.mul (sub K (xs K P F sgn k) (xs K P F sgn j)) (hv K P F)) (q3 K P F))))
        (sub K (K.mul (K.mul (K.mul (hv K P F) (hv K P F)) (K.mul (sub K (xs K P F sgn k) (xs K P F sgn j)) (hv K P F))) (q3 K P F)) (K.mul (K.mul (K.mul (hv K P F) (hv K P F)) (K.mul (sub K (xs K P F sgn k) (xs K P F sgn j)) (hv K P F))) (hv K P F))))
        (sub K (half K P F (half K P F (K.mul (K.mul (K.mul (hv K P F) (hv K P F)) (K.mul (hv K P F) (hv K P F))) ε))) (K.mul (K.mul (two K) (K.mul (S16 K) (K.add (two K) (two K)))) (LibGeomCauchy.pw K (hv K P F) N1))))
        (sub K (half K P F (K.mul (K.mul (K.mul (hv K P F) (hv K P F)) (K.mul (hv K P F) (hv K P F))) ε)) (K.mul (S16 K) (LibGeomCauchy.pw K (hv K P F) N2)))
      = K.add (K.add (K.add (K.add (half K P F (half K P F (half K P F (K.mul (K.mul (K.mul (hv K P F) (hv K P F)) (K.mul (hv K P F) (hv K P F))) ε)))) (half K P F (half K P F (half K P F (K.mul (K.mul (K.mul (hv K P F) (hv K P F)) (K.mul (hv K P F) (hv K P F))) ε))))) (half K P F (half K P F (K.mul (K.mul (K.mul (hv K P F) (hv K P F)) (K.mul (hv K P F) (hv K P F))) ε)))) (half K P F (K.mul (K.mul (K.mul (hv K P F) (hv K P F)) (K.mul (hv K P F) (hv K P F))) ε))) (K.neg (K.mul (K.mul (K.mul (hv K P F) (hv K P F)) (K.mul (sub K (xs K P F sgn k) (xs K P F sgn j)) (hv K P F))) (hv K P F))) := by
      unfold Ak two; unfold sub; lib_ring
    rw [eqA, show K.add (K.add (K.add (K.add (half K P F (half K P F (half K P F (K.mul (K.mul (K.mul (hv K P F) (hv K P F)) (K.mul (hv K P F) (hv K P F))) ε)))) (half K P F (half K P F (half K P F (K.mul (K.mul (K.mul (hv K P F) (hv K P F)) (K.mul (hv K P F) (hv K P F))) ε))))) (half K P F (half K P F (K.mul (K.mul (K.mul (hv K P F) (hv K P F)) (K.mul (hv K P F) (hv K P F))) ε)))) (half K P F (K.mul (K.mul (K.mul (hv K P F) (hv K P F)) (K.mul (hv K P F) (hv K P F))) ε))) (K.neg (K.mul (K.mul (K.mul (hv K P F) (hv K P F)) (K.mul (sub K (xs K P F sgn k) (xs K P F sgn j)) (hv K P F))) (hv K P F)))
      = sub K (K.mul (K.mul (K.mul (hv K P F) (hv K P F)) (K.mul (hv K P F) (hv K P F))) ε) (K.mul (K.mul (K.mul (hv K P F) (hv K P F)) (K.mul (sub K (xs K P F sgn k) (xs K P F sgn j)) (hv K P F))) (hv K P F)) by unfold sub; lib_lc K [H1, H2, H3] [K.one, K.one, K.one]] at st1
    exact st1
  show P.nn (sub K ε (sub K (xs K P F sgn k) (xs K P F sgn j)))
  have t := P.nn_mul _ _ (LibCsSnCauchy2.s16_nn K P) s1
  rw [show K.mul (S16 K) (sub K (K.mul (K.mul (K.mul (hv K P F) (hv K P F)) (K.mul (hv K P F) (hv K P F))) ε) (K.mul (K.mul (K.mul (hv K P F) (hv K P F)) (K.mul (sub K (xs K P F sgn k) (xs K P F sgn j)) (hv K P F))) (hv K P F))) = sub K ε (sub K (xs K P F sgn k) (xs K P F sgn j)) by
    unfold S16 two at *; unfold sub at *
    lib_lc K [E] [K.mul (K.mul (K.add ε (K.neg (K.add (xs K P F sgn k) (K.neg (xs K P F sgn j)))))
      (K.add (K.mul (K.add K.one K.one) (hv K P F)) K.one))
      (K.add (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.mul (hv K P F) (hv K P F))) K.one)]] at t
  exact t

include h10 sgn_t sgn_f in
/-- **The approximate zeros x_k form a Cauchy sequence.** -/
theorem xs_cauchy (arch : ∀ x, ∃ n, le K P x (castN K n)) (Cf Sf : R → R)
    (hC : ∀ x, P.nn x → le K P x (two K) → SConv K P (kSp K P) (cs K P F x) (Cf x))
    (hS : ∀ x, P.nn x → le K P x K.one → SConv K P (kSp K P) (sn K P F x) (Sf x)) :
    Cauchy K P (xs K P F sgn) := fun ε hε => by
  have hp := LibExpLimNeZero.hv_pos K P F h10
  have hδ : PosE K P (K.mul (K.mul (K.mul (hv K P F) (hv K P F)) (K.mul (hv K P F) (hv K P F))) ε) := LibSConvRecip.posE_mul K P F
    (LibSConvRecip.posE_mul K P F (LibSConvRecip.posE_mul K P F hp hp) (LibSConvRecip.posE_mul K P F hp hp)) hε
  have hd1 := half_pos K P F hδ
  have hD1 : P.nn (K.mul (two K) (K.mul (S16 K) (K.add (two K) (two K)))) := P.nn_mul _ _ (LibGeomCauchy.nn_two K P) (P.nn_mul _ _ (LibCsSnCauchy2.s16_nn K P)
    (P.nn_add _ _ (LibGeomCauchy.nn_two K P) (LibGeomCauchy.nn_two K P)))
  obtain ⟨N1, hN1⟩ := pw_small K P F h10 arch _ hD1 (half_pos K P F hd1)
  obtain ⟨N2, hN2⟩ := pw_small K P F h10 arch _ (LibCsSnCauchy2.s16_nn K P) hd1
  refine ⟨N1, fun m n hm hn => ?_⟩
  have dir := fun {j k : Nat} (hj : N1 ≤ j) (hk : N1 ≤ k) (hjk : le K P (xs K P F sgn j) (xs K P F sgn k)) =>
    xs_dir K P F h10 sgn sgn_t sgn_f arch Cf Sf hC hS hε (hN1 N1 (Nat.le_refl N1)) (hN2 N2 (Nat.le_refl N2)) hj hk hjk
  cases hs : sgn (sub K (xs K P F sgn n) (xs K P F sgn m)) with
  | true =>
    have hmn : le K P (xs K P F sgn m) (xs K P F sgn n) := sgn_t _ hs
    refine ⟨?_, dir hm hn hmn⟩
    have t := P.nn_add _ _ hε.1 hmn
    show P.nn (sub K ε (sub K (xs K P F sgn m) (xs K P F sgn n)))
    rw [show K.add ε (sub K (xs K P F sgn n) (xs K P F sgn m)) = sub K ε (sub K (xs K P F sgn m) (xs K P F sgn n)) by
      unfold sub; lib_ring] at t
    exact t
  | false =>
    have hnm : le K P (xs K P F sgn n) (xs K P F sgn m) := by
      have t := sgn_f _ hs
      show P.nn (sub K (xs K P F sgn m) (xs K P F sgn n))
      rw [show K.neg (sub K (xs K P F sgn n) (xs K P F sgn m)) = sub K (xs K P F sgn m) (xs K P F sgn n) by unfold sub; lib_ring] at t
      exact t
    refine ⟨dir hn hm hnm, ?_⟩
    have t := P.nn_add _ _ hε.1 hnm
    show P.nn (sub K ε (sub K (xs K P F sgn n) (xs K P F sgn m)))
    rw [show K.add ε (sub K (xs K P F sgn m) (xs K P F sgn n)) = sub K ε (sub K (xs K P F sgn n) (xs K P F sgn m)) by
      unfold sub; lib_ring] at t
    exact t

/-- **π/2 as a Cauchy real**: the approximate zeros of the cosine in [1, 2]. -/
def halfPi (arch : ∀ x, ∃ n, le K P x (castN K n)) (Cf Sf : R → R)
    (hC : ∀ x, P.nn x → le K P x (two K) → SConv K P (kSp K P) (cs K P F x) (Cf x))
    (hS : ∀ x, P.nn x → le K P x K.one → SConv K P (kSp K P) (sn K P F x) (Sf x)) : LibCReal.CR K P :=
  ⟨xs K P F sgn, xs_cauchy K P F h10 sgn sgn_t sgn_f arch Cf Sf hC hS⟩

include h10 sgn_t sgn_f in
/-- **π/2 lies in [1, 2] and the cosine vanishes there**: every term r_k is in [1, 2] and |cos r_k| ≤ 64 (1/2)^k + e. -/
theorem half_pi (arch : ∀ x, ∃ n, le K P x (castN K n)) (Cf Sf : R → R)
    (hC : ∀ x, P.nn x → le K P x (two K) → SConv K P (kSp K P) (cs K P F x) (Cf x))
    (hS : ∀ x, P.nn x → le K P x K.one → SConv K P (kSp K P) (sn K P F x) (Sf x)) (k : Nat) :
    le K P K.one ((halfPi K P F h10 sgn sgn_t sgn_f arch Cf Sf hC hS).1 k) ∧
      le K P ((halfPi K P F h10 sgn sgn_t sgn_f arch Cf Sf hC hS).1 k) (two K) ∧
      ∀ e, PosE K P e → Close K P (K.add (Ak K P F k) e) (Cf ((halfPi K P F h10 sgn sgn_t sgn_f arch Cf Sf hC hS).1 k)) K.zero :=
  ⟨(xs_in K P F h10 sgn k).1, le_trans K P (xs_in K P F h10 sgn k).2.1 (xs_in K P F h10 sgn k).2.2,
    cf_xs_small K P F h10 sgn sgn_t sgn_f Cf hC k⟩

end LibHalfPi

#print axioms LibHalfPi.cf_xs_small
#print axioms LibHalfPi.pw_pos
#print axioms LibHalfPi.pw_le_one
#print axioms LibHalfPi.q3_ge_h
#print axioms LibHalfPi.xs_dir
#print axioms LibHalfPi.xs_cauchy
#print axioms LibHalfPi.halfPi
#print axioms LibHalfPi.half_pi
