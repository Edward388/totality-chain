/-
  lib/PiBounds2.lean — T46 shared library: π/2 lies in [3/2, 13/8], i.e. 3 ≤ π ≤ 13/4
  (Archimedean ordered field with a sign test, 1 ≠ 0; h = 1/2; Cf, Sf limit functions of the cosine on [0, 2], the sine on [0, 1]).
    num_lo, num_hi           h⁴ − h⁷ − 18 h¹² ≥ 0,  h⁶ − h⁷ − 18 h¹² ≥ 0
    ak_le                    13 ≤ k ⇒ 64 (1/2)^k ≤ h⁷
    zero_ge, zero_le         1 ≤ r ≤ 2, |Cf r| ≤ A + e for all e > 0, A ≤ h⁷ ⇒ 3/2 ≤ r, r ≤ 13/8
    half_pi_in               13 ≤ k ⇒ 3/2 ≤ r_k ≤ 13/8 for the terms r_k of π/2 (lib/HalfPi)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PiBounds
import lib.HalfPi

namespace LibPiBounds2
open DetChain LibRing LibCS LibGron LibCauchy LibIVTRoot LibMetricTop LibSeqCont LibExpCauchy LibSConvPoly LibExpBound
  LibLeibnizTest LibSinCosSeries LibCsAltTwo LibPiBounds LibEtBound2 LibCsDecr12 LibCsDecrFun LibHalfPi

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)
  (sgn : R → Bool) (sgn_t : ∀ x, sgn x = true → P.nn x) (sgn_f : ∀ x, sgn x = false → P.nn (K.neg x))

include h10 in
theorem num_lo : P.nn (sub K (sub K (K.mul (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F))) (K.mul (castN K 18) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)))) := by
  have hh2 : K.add (hv K P F) (hv K P F) = K.one := by
    have t := hv_two K P F h10; unfold two at t; lib_lc K [t] [K.one]
  have hh : K.mul (castN K 2) (hv K P F) = K.one := by
    show K.mul (K.add K.one (K.add K.one K.zero)) (hv K P F) = K.one; lib_lc K [hh2] [K.one]
  have e : K.mul (castN K 4096) (sub K (sub K (K.mul (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F))) (K.mul (castN K 18) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)))) = castN K 206 :=
    LibPiBounds.close_z K (s := (K.mul (K.add (K.mul (castN K 206) K.one) (K.add (K.mul (castN K 206) (K.mul K.one (K.mul (castN K 2) (hv K P F)))) (K.add (K.mul (castN K 206) (K.mul (K.mul K.one (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F)))) (K.add (K.mul (castN K 206) (K.mul (K.mul (K.mul K.one (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F)))) (K.add (K.mul (K.neg (castN K 50)) (K.mul (K.mul (K.mul (K.mul K.one (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F)))) (K.add (K.mul (K.neg (castN K 50)) (K.mul (K.mul (K.mul (K.mul (K.mul K.one (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F)))) (K.add (K.mul (K.neg (castN K 50)) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F)))) (K.add (K.mul (K.neg (castN K 18)) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F)))) (K.add (K.mul (K.neg (castN K 18)) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F)))) (K.add (K.mul (K.neg (castN K 18)) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F)))) (K.add (K.mul (K.neg (castN K 18)) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F)))) (K.mul (K.neg (castN K 18)) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))))))))))))))) (sub K (K.mul (castN K 2) (hv K P F)) K.one))) (by unfold sub; lib_ringz)
      (by rw [LibLC.sub_zero_of K hh]; lib_ringz)
  exact LibPiBounds.nn_of_mul K P F (LibOF.nn_castN K P 4096) (castN_ne K P F h10 4095) e (LibOF.nn_castN K P 206)

include h10 in
theorem num_hi : P.nn (sub K (sub K (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F))) (K.mul (castN K 18) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)))) := by
  have hh2 : K.add (hv K P F) (hv K P F) = K.one := by
    have t := hv_two K P F h10; unfold two at t; lib_lc K [t] [K.one]
  have hh : K.mul (castN K 2) (hv K P F) = K.one := by
    show K.mul (K.add K.one (K.add K.one K.zero)) (hv K P F) = K.one; lib_lc K [hh2] [K.one]
  have e : K.mul (castN K 4096) (sub K (sub K (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F))) (K.mul (castN K 18) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)))) = castN K 14 :=
    LibPiBounds.close_z K (s := (K.mul (K.add (K.mul (castN K 14) K.one) (K.add (K.mul (castN K 14) (K.mul K.one (K.mul (castN K 2) (hv K P F)))) (K.add (K.mul (castN K 14) (K.mul (K.mul K.one (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F)))) (K.add (K.mul (castN K 14) (K.mul (K.mul (K.mul K.one (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F)))) (K.add (K.mul (castN K 14) (K.mul (K.mul (K.mul (K.mul K.one (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F)))) (K.add (K.mul (castN K 14) (K.mul (K.mul (K.mul (K.mul (K.mul K.one (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F)))) (K.add (K.mul (K.neg (castN K 50)) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F)))) (K.add (K.mul (K.neg (castN K 18)) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F)))) (K.add (K.mul (K.neg (castN K 18)) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F)))) (K.add (K.mul (K.neg (castN K 18)) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F)))) (K.add (K.mul (K.neg (castN K 18)) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F)))) (K.mul (K.neg (castN K 18)) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))) (K.mul (castN K 2) (hv K P F))))))))))))))) (sub K (K.mul (castN K 2) (hv K P F)) K.one))) (by unfold sub; lib_ringz)
      (by rw [LibLC.sub_zero_of K hh]; lib_ringz)
  exact LibPiBounds.nn_of_mul K P F (LibOF.nn_castN K P 4096) (castN_ne K P F h10 4095) e (LibOF.nn_castN K P 14)

include h10 in
theorem ak_le (k : Nat) (hk : 13 ≤ k) : le K P (Ak K P F k) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) := by
  have hh2 : K.add (hv K P F) (hv K P F) = K.one := by
    have t := hv_two K P F h10; unfold two at t; lib_lc K [t] [K.one]
  obtain ⟨j, hj⟩ := Nat.le.dest hk
  have hj' : k = j + 13 := by rw [← hj]; exact Nat.add_comm 13 j
  subst hj'
  have p1 := pw_le_one K P F h10 j
  unfold le at p1 ⊢
  have p13 : P.nn (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) := LibGeomCauchy.pw_nn K P (hv_nn K P F h10) 13
  have n2 := LibGeomCauchy.nn_two K P
  rw [show sub K (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (Ak K P F (j + 13)) = K.mul (K.mul (K.mul (S16 K) (K.add (two K) (two K))) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)))
      (sub K K.one (LibGeomCauchy.pw K (hv K P F) j)) by
    show sub K (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (K.mul (K.mul (S16 K) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (LibGeomCauchy.pw K (hv K P F) j) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F))) (K.add (two K) (two K))) = _
    unfold S16 two sub; lib_lc K [hh2] [K.neg (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (K.add (K.add (K.add (K.add (K.add K.one (K.mul K.one (K.add (hv K P F) (hv K P F)))) (K.mul (K.mul K.one (K.add (hv K P F) (hv K P F))) (K.add (hv K P F) (hv K P F)))) (K.mul (K.mul (K.mul K.one (K.add (hv K P F) (hv K P F))) (K.add (hv K P F) (hv K P F))) (K.add (hv K P F) (hv K P F)))) (K.mul (K.mul (K.mul (K.mul K.one (K.add (hv K P F) (hv K P F))) (K.add (hv K P F) (hv K P F))) (K.add (hv K P F) (hv K P F))) (K.add (hv K P F) (hv K P F)))) (K.mul (K.mul (K.mul (K.mul (K.mul K.one (K.add (hv K P F) (hv K P F))) (K.add (hv K P F) (hv K P F))) (K.add (hv K P F) (hv K P F))) (K.add (hv K P F) (hv K P F))) (K.add (hv K P F) (hv K P F)))))]]
  exact P.nn_mul _ _ (P.nn_mul _ _ (P.nn_mul _ _ (P.nn_mul _ _ (P.nn_mul _ _ n2 n2) (P.nn_mul _ _ n2 n2)) (P.nn_add _ _ n2 n2)) p13) p1

include h10 in
theorem x1_facts : P.nn (K.mul (castN K 3) (hv K P F)) ∧ le K P (K.mul (castN K 3) (hv K P F)) (two K) ∧ le K P K.one (K.mul (castN K 3) (hv K P F)) := by
  have hh2 : K.add (hv K P F) (hv K P F) = K.one := by
    have t := hv_two K P F h10; unfold two at t; lib_lc K [t] [K.one]
  have hn := hv_nn K P F h10
  refine ⟨P.nn_mul _ _ (LibOF.nn_castN K P 3) hn, ?_, ?_⟩
  · unfold le; rw [show sub K (two K) (K.mul (castN K 3) (hv K P F)) = hv K P F by unfold two sub; lib_lc K [hh2] [K.neg (K.add K.one K.one)]]
    exact hn
  · unfold le; rw [show sub K (K.mul (castN K 3) (hv K P F)) K.one = hv K P F by unfold sub; lib_lc K [hh2] [K.one]]
    exact hn

include h10 in
theorem x2_facts : P.nn (K.mul (castN K 13) (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F))) ∧ le K P (K.mul (castN K 13) (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F))) (two K) ∧ le K P K.one (K.mul (castN K 13) (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F))) := by
  have hh2 : K.add (hv K P F) (hv K P F) = K.one := by
    have t := hv_two K P F h10; unfold two at t; lib_lc K [t] [K.one]
  have hn := hv_nn K P F h10
  have h3 : P.nn (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F)) := P.nn_mul _ _ (P.nn_mul _ _ (P.nn_mul _ _ (LibOF.nn_one K P) hn) hn) hn
  refine ⟨P.nn_mul _ _ (LibOF.nn_castN K P 13) h3, ?_, ?_⟩
  · unfold le
    rw [show sub K (two K) (K.mul (castN K 13) (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F))) = K.mul (castN K 3) (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F)) by
      unfold two sub; lib_lc K [hh2] [K.neg (K.mul (K.add K.one K.one) (K.add (K.mul (K.mul K.one (K.add (hv K P F) (hv K P F))) (K.add (hv K P F) (hv K P F))) (K.add (K.add (hv K P F) (hv K P F)) K.one)))]]
    exact P.nn_mul _ _ (LibOF.nn_castN K P 3) h3
  · unfold le
    rw [show sub K (K.mul (castN K 13) (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F))) K.one = K.mul (castN K 5) (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F)) by
      unfold sub; lib_lc K [hh2] [(K.add (K.mul (K.mul K.one (K.add (hv K P F) (hv K P F))) (K.add (hv K P F) (hv K P F))) (K.add (K.add (hv K P F) (hv K P F)) K.one))]]
    exact P.nn_mul _ _ (LibOF.nn_castN K P 5) h3

/-- g = h²·(h·q3) > 0, and d·g ≥ 0 shape: −(h²((d h) q3)) ≥ 0 ⇒ −d ≥ 0. -/
theorem neg_of_g {d : R} (h10 : K.one ≠ K.zero)
    (hn : P.nn (K.neg (K.mul (K.mul (hv K P F) (hv K P F)) (K.mul (K.mul d (hv K P F)) (q3 K P F))))) : P.nn (K.neg d) := by
  have hp := LibExpLimNeZero.hv_pos K P F h10
  have hq : PosE K P (q3 K P F) := ⟨LibCRealInv.nn_ge K P hp.1 (q3_ge_h K P F h10), LibCRealInv.ne_ge K P F hp (q3_ge_h K P F h10)⟩
  have hg : PosE K P (K.mul (K.mul (hv K P F) (hv K P F)) (K.mul (hv K P F) (q3 K P F))) :=
    LibSConvRecip.posE_mul K P F (LibSConvRecip.posE_mul K P F hp hp) (LibSConvRecip.posE_mul K P F hp hq)
  have mi := F.mul_inv _ hg.2
  have t : K.neg d = K.mul (F.inv (K.mul (K.mul (hv K P F) (hv K P F)) (K.mul (hv K P F) (q3 K P F))))
      (K.neg (K.mul (K.mul (hv K P F) (hv K P F)) (K.mul (K.mul d (hv K P F)) (q3 K P F)))) := by
    lib_lc K [mi] [d]
  rw [t]; exact P.nn_mul _ _ (LibOF.nn_inv K P F _ hg.1 hg.2) hn

include h10 sgn_t sgn_f in
/-- **An approximate zero of the cosine in [1, 2] is ≥ 3/2.** -/
theorem zero_ge (arch : ∀ x, ∃ n, le K P x (castN K n)) (Cf Sf : R → R)
    (hC : ∀ x, P.nn x → le K P x (two K) → SConv K P (kSp K P) (cs K P F x) (Cf x))
    (hS : ∀ x, P.nn x → le K P x K.one → SConv K P (kSp K P) (sn K P F x) (Sf x))
    {r A : R} (hr1 : le K P K.one r) (hr2 : le K P r (two K)) (hA : le K P A (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)))
    (hc : ∀ e, PosE K P e → Close K P (K.add A e) (Cf r) K.zero) : le K P (K.mul (castN K 3) (hv K P F)) r := by
  cases hs : sgn (sub K r (K.mul (castN K 3) (hv K P F))) with
  | true => exact sgn_t _ hs
  | false =>
    have hxy : le K P r (K.mul (castN K 3) (hv K P F)) := by
      unfold le; rw [show sub K (K.mul (castN K 3) (hv K P F)) r = K.neg (sub K r (K.mul (castN K 3) (hv K P F))) by unfold sub; lib_ring]; exact sgn_f _ hs
    obtain ⟨_, x2, _⟩ := x1_facts K P F h10
    have ep := pw_pos K P F (LibExpLimNeZero.hv_pos K P F h10) 12
    have t := cs_decr_fun K P F h10 arch Cf Sf hC hS hr1 hxy x2 _ ep (pw_le_one K P F h10 12)
    have c1 := (hc _ ep).1
    have c2 := cos_three_halves K P F h10 (hC _ (x1_facts K P F h10).1 x2) _ ep
    have nm := num_lo K P F h10
    unfold le at t c1 c2 hA
    have s := P.nn_add _ _ (P.nn_add _ _ (P.nn_add _ _ (P.nn_add _ _ t c1) c2) hA) nm
    have d := neg_of_g K P F h10 (d := sub K (K.mul (castN K 3) (hv K P F)) r) (by
      rw [show K.neg (K.mul (K.mul (hv K P F) (hv K P F)) (K.mul (K.mul (sub K (K.mul (castN K 3) (hv K P F)) r) (hv K P F)) (q3 K P F))) =
          K.add (K.add (K.add (K.add
            (sub K (sub K (Cf r) (Cf (K.mul (castN K 3) (hv K P F)))) (sub K (K.mul (K.mul (hv K P F) (hv K P F)) (K.mul (K.mul (sub K (K.mul (castN K 3) (hv K P F)) r) (hv K P F)) (q3 K P F))) (K.mul (S16 K) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)))))
            (sub K (K.add A (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F))) (sub K (Cf r) K.zero)))
            (sub K (Cf (K.mul (castN K 3) (hv K P F))) (sub K (K.mul (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)))))
            (sub K (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) A))
            (sub K (sub K (K.mul (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F))) (K.mul (castN K 18) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)))) by
          unfold S16 two sub; lib_ring]
      exact s)
    unfold le; rw [show sub K r (K.mul (castN K 3) (hv K P F)) = K.neg (sub K (K.mul (castN K 3) (hv K P F)) r) by unfold sub; lib_ring]; exact d

include h10 sgn_t sgn_f in
/-- **An approximate zero of the cosine in [1, 2] is ≤ 13/8.** -/
theorem zero_le (arch : ∀ x, ∃ n, le K P x (castN K n)) (Cf Sf : R → R)
    (hC : ∀ x, P.nn x → le K P x (two K) → SConv K P (kSp K P) (cs K P F x) (Cf x))
    (hS : ∀ x, P.nn x → le K P x K.one → SConv K P (kSp K P) (sn K P F x) (Sf x))
    {r A : R} (hr1 : le K P K.one r) (hr2 : le K P r (two K)) (hA : le K P A (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)))
    (hc : ∀ e, PosE K P e → Close K P (K.add A e) (Cf r) K.zero) : le K P r (K.mul (castN K 13) (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F))) := by
  cases hs : sgn (sub K (K.mul (castN K 13) (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F))) r) with
  | true => exact sgn_t _ hs
  | false =>
    have hxy : le K P (K.mul (castN K 13) (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F))) r := by
      unfold le; rw [show sub K r (K.mul (castN K 13) (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F))) = K.neg (sub K (K.mul (castN K 13) (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F))) r) by unfold sub; lib_ring]; exact sgn_f _ hs
    obtain ⟨x0, x2, x1⟩ := x2_facts K P F h10
    have ep := pw_pos K P F (LibExpLimNeZero.hv_pos K P F h10) 12
    have t := cs_decr_fun K P F h10 arch Cf Sf hC hS x1 hxy hr2 _ ep (pw_le_one K P F h10 12)
    have c1 := (hc _ ep).2
    have c2 := cos_thirteen_eighths K P F h10 (hC _ x0 x2) _ ep
    have nm := num_hi K P F h10
    unfold le at t c1 c2 hA
    have s := P.nn_add _ _ (P.nn_add _ _ (P.nn_add _ _ (P.nn_add _ _ t c1) c2) hA) nm
    have d := neg_of_g K P F h10 (d := sub K r (K.mul (castN K 13) (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F)))) (by
      rw [show K.neg (K.mul (K.mul (hv K P F) (hv K P F)) (K.mul (K.mul (sub K r (K.mul (castN K 13) (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F)))) (hv K P F)) (q3 K P F))) =
          K.add (K.add (K.add (K.add
            (sub K (sub K (Cf (K.mul (castN K 13) (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F)))) (Cf r)) (sub K (K.mul (K.mul (hv K P F) (hv K P F)) (K.mul (K.mul (sub K r (K.mul (castN K 13) (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F)))) (hv K P F)) (q3 K P F))) (K.mul (S16 K) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)))))
            (sub K (K.add A (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F))) (sub K K.zero (Cf r))))
            (sub K (sub K (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F))) (Cf (K.mul (castN K 13) (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F))))))
            (sub K (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) A))
            (sub K (sub K (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F))) (K.mul (castN K 18) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)) (hv K P F)))) by
          unfold S16 two sub; lib_ring]
      exact s)
    unfold le; rw [show sub K (K.mul (castN K 13) (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F))) r = K.neg (sub K r (K.mul (castN K 13) (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F)))) by unfold sub; lib_ring]; exact d

include h10 sgn_t sgn_f in
/-- **π/2 ∈ [3/2, 13/8]**: every term r_k (k ≥ 13) of the Cauchy real π/2 of lib/HalfPi lies in [3/2, 13/8]. -/
theorem half_pi_in (arch : ∀ x, ∃ n, le K P x (castN K n)) (Cf Sf : R → R)
    (hC : ∀ x, P.nn x → le K P x (two K) → SConv K P (kSp K P) (cs K P F x) (Cf x))
    (hS : ∀ x, P.nn x → le K P x K.one → SConv K P (kSp K P) (sn K P F x) (Sf x)) (k : Nat) (hk : 13 ≤ k) :
    le K P (K.mul (castN K 3) (hv K P F)) ((halfPi K P F h10 sgn sgn_t sgn_f arch Cf Sf hC hS).1 k) ∧
      le K P ((halfPi K P F h10 sgn sgn_t sgn_f arch Cf Sf hC hS).1 k) (K.mul (castN K 13) (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (hv K P F))) := by
  obtain ⟨a1, a2, a3⟩ := half_pi K P F h10 sgn sgn_t sgn_f arch Cf Sf hC hS k
  exact ⟨zero_ge K P F h10 sgn sgn_t sgn_f arch Cf Sf hC hS a1 a2 (ak_le K P F h10 k hk) a3,
    zero_le K P F h10 sgn sgn_t sgn_f arch Cf Sf hC hS a1 a2 (ak_le K P F h10 k hk) a3⟩

end LibPiBounds2

#print axioms LibPiBounds2.num_lo
#print axioms LibPiBounds2.num_hi
#print axioms LibPiBounds2.ak_le
#print axioms LibPiBounds2.x1_facts
#print axioms LibPiBounds2.x2_facts
#print axioms LibPiBounds2.neg_of_g
#print axioms LibPiBounds2.zero_ge
#print axioms LibPiBounds2.zero_le
#print axioms LibPiBounds2.half_pi_in
