/-
  lib/ArcSinSeq.lean — T46 shared library: the sine takes every intermediate value given as a Cauchy sequence
  (target τ with |τ_n − τ_m| ≤ c'2^-n + c'2^-m), on [a, b] ⊆ [0, 1] (agent3 T45C-b5b: the angle of a real point).
    arcsin_seq   sn a (n+1) ≤ τ n + 16·2^-n, τ n − 16·2^-n ≤ sn b (n+1) ⇒ ∃ θ ∈ [a, b] Cauchy, sn θ_n (n+1) ≈ τ
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ArcSinIVT
import lib.LocIVTSeq

namespace LibArcSinSeq
open DetChain LibRing LibCS LibGron LibCauchy LibCReal LibIVTRoot LibGeomCauchy LibIVTFun LibLocIVT1 LibLocIVT2
  LibSinCosSeries LibEtBound2 LibCsSnCauchy2 LibCsSnLip2 LibSnDiag LibSnSlope LibSConvPoly LibCsSnCauchy LibLeibnizTest
  LibArcSinIVT LibLocIVTSeq

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)
  (sgn : R → Bool) (sgn_t : ∀ x, sgn x = true → P.nn x) (sgn_f : ∀ x, sgn x = false → P.nn (K.neg x))

include h10 sgn_t sgn_f in
/-- **Intermediate values of the sine on [a, b] ⊆ [0, 1], real target.** -/
theorem arcsin_seq (arch : ∀ x, ∃ n, le K P x (castN K n)) (a b c' : R) (τ : Nat → R) (hc1 : P.nn c')
    (ha0 : P.nn a) (hab : le K P a b) (hb1 : le K P b K.one)
    (hτ : ∀ n m, le K P (τ n) (K.add (τ m) (K.add (K.mul c' (LibGeomCauchy.pw K (hv K P F) m))
      (K.mul c' (LibGeomCauchy.pw K (hv K P F) n)))))
    (hA : ∀ n, le K P (sn K P F a (n + 1)) (K.add (τ n) (K.mul (S16 K) (LibGeomCauchy.pw K (hv K P F) n))))
    (hB : ∀ n, le K P (sub K (τ n) (K.mul (S16 K) (LibGeomCauchy.pw K (hv K P F) n))) (sn K P F b (n + 1))) :
    ∃ θ : CR K P, Eqv K P (fun n => sn K P F (θ.1 n) (n + 1)) τ ∧ ∀ n, le K P a (θ.1 n) ∧ le K P (θ.1 n) b := by
  have eN : ∀ n, P.nn (K.mul (S16 K) (LibGeomCauchy.pw K (hv K P F) n)) := fun n =>
    P.nn_mul _ _ (s16_nn K P) (LibGeomCauchy.pw_nn K P (hv_nn K P F h10) n)
  have x0 : ∀ x, le K P a x → P.nn x := fun x hx => by
    have t := P.nn_add _ _ ha0 hx
    rw [show K.add a (sub K x a) = x by unfold sub; lib_ring] at t
    exact t
  refine loc_ivt_seq K P F h10 sgn sgn_t sgn_f (fun n x => sn K P F x (n + 1)) τ (S16 K) c' (K.mul (S16 K) (two K))
    (K.mul (hv K P F) (hv K P F)) a b (s16_nn K P) hc1 (P.nn_mul _ _ (s16_nn K P) (LibGeomCauchy.nn_two K P))
    (q4_pos K P F h10) hab ?_ ?_ ?_ hτ hA hB arch
  · intro n x y hax hxy hyb
    have t := sn_slope_partial K P F h10 (x0 x hax) hxy (le_trans K P hyb hb1) n
    have t' : P.nn (sub K (sub K (sn K P F y (n + 1)) (sn K P F x (n + 1))) (K.mul (K.mul (hv K P F) (hv K P F)) (sub K y x))) := t
    show P.nn (sub K (K.add (sub K (sn K P F y (n + 1)) (sn K P F x (n + 1)))
      (K.add (K.mul (S16 K) (LibGeomCauchy.pw K (hv K P F) n)) (K.mul (S16 K) (LibGeomCauchy.pw K (hv K P F) n))))
      (K.mul (K.mul (hv K P F) (hv K P F)) (sub K y x)))
    rw [show sub K (K.add (sub K (sn K P F y (n + 1)) (sn K P F x (n + 1)))
      (K.add (K.mul (S16 K) (LibGeomCauchy.pw K (hv K P F) n)) (K.mul (S16 K) (LibGeomCauchy.pw K (hv K P F) n))))
      (K.mul (K.mul (hv K P F) (hv K P F)) (sub K y x))
      = K.add (sub K (sub K (sn K P F y (n + 1)) (sn K P F x (n + 1))) (K.mul (K.mul (hv K P F) (hv K P F)) (sub K y x)))
          (K.add (K.mul (S16 K) (LibGeomCauchy.pw K (hv K P F) n)) (K.mul (S16 K) (LibGeomCauchy.pw K (hv K P F) n))) by
      unfold sub; lib_ring]
    exact P.nn_add _ _ t' (P.nn_add _ _ (eN n) (eN n))
  · intro n m x hax hxb
    exact sn_cross K P F h10 (unit_two K P (x0 x hax) (le_trans K P hxb hb1)) n m
  · intro n x y hax hxy hyb
    have hxy' : P.nn (sub K y x) := hxy
    have hd : Close K P (sub K y x) x y := by
      refine ⟨?_, le_refl K P _⟩
      show P.nn (sub K (sub K y x) (sub K x y))
      rw [show sub K (sub K y x) (sub K x y) = K.add (sub K y x) (sub K y x) by unfold sub; lib_ring]
      exact P.nn_add _ _ hxy' hxy'
    have c := sn_lip2 K P F h10 (unit_two K P (x0 x hax) (le_trans K P (le_trans K P hxy hyb) hb1))
      (unit_two K P (x0 y (le_trans K P hax hxy)) (le_trans K P hyb hb1)) hd (n + 1)
    refine le_trans K P c.2 ?_
    show P.nn (sub K (K.add (K.mul (K.mul (S16 K) (two K)) (sub K y x))
      (K.add (K.mul (S16 K) (LibGeomCauchy.pw K (hv K P F) n)) (K.mul (S16 K) (LibGeomCauchy.pw K (hv K P F) n))))
      (K.mul (K.mul (sub K y x) (S16 K)) (two K)))
    rw [show sub K (K.add (K.mul (K.mul (S16 K) (two K)) (sub K y x))
      (K.add (K.mul (S16 K) (LibGeomCauchy.pw K (hv K P F) n)) (K.mul (S16 K) (LibGeomCauchy.pw K (hv K P F) n))))
      (K.mul (K.mul (sub K y x) (S16 K)) (two K))
      = K.add (K.mul (S16 K) (LibGeomCauchy.pw K (hv K P F) n)) (K.mul (S16 K) (LibGeomCauchy.pw K (hv K P F) n)) by
      unfold sub; lib_ring]
    exact P.nn_add _ _ (eN n) (eN n)

end LibArcSinSeq

#print axioms LibArcSinSeq.arcsin_seq
