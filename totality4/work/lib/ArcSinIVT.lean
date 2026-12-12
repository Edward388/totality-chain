/-
  lib/ArcSinIVT.lean — T46 shared library: the sine takes every intermediate value on [a, b] ⊆ [0, 1]
  (Archimedean ordered field with a sign test, 1 ≠ 0; agent3 T45C-b5 (R3) applied to sin; lib/LocIVT2, lib/SnSlope,
  lib/SnDiag, lib/CsSnLip2).
    bS_seg_le     Σ_{n ≤ k < n+j} 16·2^-(2k+1) ≤ 16 (2^-n − 2^-(n+j))
    sn_tail       |sn x (n + j) − sn x n| ≤ 16·2^-n for |x| ≤ 2
    sn_cross      |sn x (n+1) − sn x (m+1)| ≤ 16·2^-n + 16·2^-m
    arcsin_ivt    sn a (n+1) ≤ t + 16·2^-n, t − 16·2^-n ≤ sn b (n+1) ⇒ ∃ θ ∈ [a, b] Cauchy, sn θ_n (n+1) → t
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.LocIVT2
import lib.SnSlope
import lib.SnDiag

namespace LibArcSinIVT
open DetChain LibRing LibCS LibGron LibCauchy LibCReal LibIVTRoot LibGeomCauchy LibIVTFun LibLocIVT1 LibLocIVT2
  LibSinCosSeries LibEtBound2 LibCsSnCauchy2 LibCsSnLip2 LibSnDiag LibSnSlope LibSConvPoly LibCsSnCauchy LibLeibnizTest

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

include h10 in
theorem bS_seg_le (n : Nat) : ∀ j, le K P (sub K (fsum K (bS K P F) (n + j)) (fsum K (bS K P F) n))
    (K.mul (S16 K) (sub K (LibGeomCauchy.pw K (hv K P F) n) (LibGeomCauchy.pw K (hv K P F) (n + j))))
  | 0 => by
    show P.nn (sub K (K.mul (S16 K) (sub K (LibGeomCauchy.pw K (hv K P F) n) (LibGeomCauchy.pw K (hv K P F) n)))
      (sub K (fsum K (bS K P F) n) (fsum K (bS K P F) n)))
    rw [show sub K (K.mul (S16 K) (sub K (LibGeomCauchy.pw K (hv K P F) n) (LibGeomCauchy.pw K (hv K P F) n)))
      (sub K (fsum K (bS K P F) n) (fsum K (bS K P F) n)) = K.zero by unfold sub; lib_ring]
    exact P.nn_zero
  | j + 1 => by
    have ih := bS_seg_le n j
    have hb : le K P (bS K P F (n + j)) (K.mul (S16 K) (LibGeomCauchy.pw K (hv K P F) (n + j + 1))) := by
      have t := pw_sub_le K P F h10 (n + j) (n + j + 1)
      rw [show n + j + 1 + (n + j) = 2 * (n + j) + 1 by lib_nat] at t
      exact t
    have hh := hv_hv K P F h10
    have ih' : P.nn (sub K (K.mul (S16 K) (sub K (LibGeomCauchy.pw K (hv K P F) n) (LibGeomCauchy.pw K (hv K P F) (n + j))))
      (sub K (fsum K (bS K P F) (n + j)) (fsum K (bS K P F) n))) := ih
    have hb' : P.nn (sub K (K.mul (S16 K) (LibGeomCauchy.pw K (hv K P F) (n + j + 1))) (bS K P F (n + j))) := hb
    show P.nn (sub K (K.mul (S16 K) (sub K (LibGeomCauchy.pw K (hv K P F) n) (K.mul (LibGeomCauchy.pw K (hv K P F) (n + j)) (hv K P F))))
      (sub K (K.add (fsum K (bS K P F) (n + j)) (bS K P F (n + j))) (fsum K (bS K P F) n)))
    have hb'' : P.nn (sub K (K.mul (S16 K) (K.mul (LibGeomCauchy.pw K (hv K P F) (n + j)) (hv K P F))) (bS K P F (n + j))) := hb'
    rw [show sub K (K.mul (S16 K) (sub K (LibGeomCauchy.pw K (hv K P F) n) (K.mul (LibGeomCauchy.pw K (hv K P F) (n + j)) (hv K P F))))
        (sub K (K.add (fsum K (bS K P F) (n + j)) (bS K P F (n + j))) (fsum K (bS K P F) n))
      = K.add (sub K (K.mul (S16 K) (sub K (LibGeomCauchy.pw K (hv K P F) n) (LibGeomCauchy.pw K (hv K P F) (n + j))))
          (sub K (fsum K (bS K P F) (n + j)) (fsum K (bS K P F) n)))
        (sub K (K.mul (S16 K) (K.mul (LibGeomCauchy.pw K (hv K P F) (n + j)) (hv K P F))) (bS K P F (n + j))) by
      unfold sub; lib_lc K [hh] [K.neg (K.mul (S16 K) (LibGeomCauchy.pw K (hv K P F) (n + j)))]]
    exact P.nn_add _ _ ih' hb''

include h10 in
/-- **Uniform tail bound for the sine partial sums.** -/
theorem sn_tail {x : R} (hx : Close K P (two K) x K.zero) (n j : Nat) :
    Close K P (K.mul (S16 K) (LibGeomCauchy.pw K (hv K P F) n)) (sn K P F x (n + j)) (sn K P F x n) := by
  have c := sn_seg K P F h10 hx n j
  refine close_mono K P (le_trans K P (bS_seg_le K P F h10 n j) ?_) c
  show P.nn (sub K (K.mul (S16 K) (LibGeomCauchy.pw K (hv K P F) n))
    (K.mul (S16 K) (sub K (LibGeomCauchy.pw K (hv K P F) n) (LibGeomCauchy.pw K (hv K P F) (n + j)))))
  rw [show sub K (K.mul (S16 K) (LibGeomCauchy.pw K (hv K P F) n))
    (K.mul (S16 K) (sub K (LibGeomCauchy.pw K (hv K P F) n) (LibGeomCauchy.pw K (hv K P F) (n + j))))
    = K.mul (S16 K) (LibGeomCauchy.pw K (hv K P F) (n + j)) by unfold sub; lib_ring]
  exact P.nn_mul _ _ (s16_nn K P) (LibGeomCauchy.pw_nn K P (hv_nn K P F h10) (n + j))

theorem le_of_bd {u v w z : R} (h1 : le K P (sub K u v) w) (h2 : le K P w z) : le K P u (K.add v z) := by
  have h1' : P.nn (sub K w (sub K u v)) := h1
  have h2' : P.nn (sub K z w) := h2
  show P.nn (sub K (K.add v z) u)
  rw [show sub K (K.add v z) u = K.add (sub K z w) (sub K w (sub K u v)) by unfold sub; lib_ring]
  exact P.nn_add _ _ h2' h1'

theorem le_add_nn_r {w z : R} (y : R) (hy : P.nn y) (h : le K P w z) : le K P w (K.add y z) := by
  have h' : P.nn (sub K z w) := h
  show P.nn (sub K (K.add y z) w)
  rw [show sub K (K.add y z) w = K.add y (sub K z w) by unfold sub; lib_ring]
  exact P.nn_add _ _ hy h'

include h10 in
/-- **Cross-precision bound for the sine partial sums.** -/
theorem sn_cross {x : R} (hx : Close K P (two K) x K.zero) (n m : Nat) :
    le K P (sn K P F x (n + 1)) (K.add (sn K P F x (m + 1))
      (K.add (K.mul (S16 K) (LibGeomCauchy.pw K (hv K P F) m)) (K.mul (S16 K) (LibGeomCauchy.pw K (hv K P F) n)))) := by
  have em := P.nn_mul _ _ (s16_nn K P) (LibGeomCauchy.pw_nn K P (hv_nn K P F h10) m)
  have en := P.nn_mul _ _ (s16_nn K P) (LibGeomCauchy.pw_nn K P (hv_nn K P F h10) n)
  cases Nat.le_total n m with
  | inl h =>
    obtain ⟨d, hd⟩ := Nat.le.dest h
    have c := sn_tail K P F h10 hx (n + 1) d
    rw [show n + 1 + d = m + 1 by rw [← hd]; lib_nat] at c
    exact le_of_bd K P c.2 (le_add_nn_r K P _ em (pw_sub_le K P F h10 1 n))
  | inr h =>
    obtain ⟨d, hd⟩ := Nat.le.dest h
    have c := sn_tail K P F h10 hx (m + 1) d
    rw [show m + 1 + d = n + 1 by rw [← hd]; lib_nat] at c
    have w : le K P (K.mul (S16 K) (LibGeomCauchy.pw K (hv K P F) (m + 1)))
        (K.add (K.mul (S16 K) (LibGeomCauchy.pw K (hv K P F) m)) (K.mul (S16 K) (LibGeomCauchy.pw K (hv K P F) n))) := by
      have t := pw_sub_le K P F h10 1 m
      have t' : P.nn (sub K (K.mul (S16 K) (LibGeomCauchy.pw K (hv K P F) m)) (K.mul (S16 K) (LibGeomCauchy.pw K (hv K P F) (m + 1)))) := t
      show P.nn (sub K (K.add (K.mul (S16 K) (LibGeomCauchy.pw K (hv K P F) m)) (K.mul (S16 K) (LibGeomCauchy.pw K (hv K P F) n)))
        (K.mul (S16 K) (LibGeomCauchy.pw K (hv K P F) (m + 1))))
      rw [show sub K (K.add (K.mul (S16 K) (LibGeomCauchy.pw K (hv K P F) m)) (K.mul (S16 K) (LibGeomCauchy.pw K (hv K P F) n)))
        (K.mul (S16 K) (LibGeomCauchy.pw K (hv K P F) (m + 1)))
        = K.add (sub K (K.mul (S16 K) (LibGeomCauchy.pw K (hv K P F) m)) (K.mul (S16 K) (LibGeomCauchy.pw K (hv K P F) (m + 1))))
          (K.mul (S16 K) (LibGeomCauchy.pw K (hv K P F) n)) by unfold sub; lib_ring]
      exact P.nn_add _ _ t' en
    exact le_of_bd K P c.1 w

theorem unit_two {x : R} (h0 : P.nn x) (h1 : le K P x K.one) : Close K P (two K) x K.zero := by
  have h1' : P.nn (sub K K.one x) := h1
  constructor
  · show P.nn (sub K (two K) (sub K x K.zero))
    rw [show sub K (two K) (sub K x K.zero) = K.add (sub K K.one x) K.one by unfold sub two; lib_ring]
    exact P.nn_add _ _ h1' (LibOF.nn_one K P)
  · show P.nn (sub K (two K) (sub K K.zero x))
    rw [show sub K (two K) (sub K K.zero x) = K.add (two K) x by unfold sub; lib_ring]
    exact P.nn_add _ _ (LibGeomCauchy.nn_two K P) h0

include h10 in
theorem q4_pos : PosE K P (K.mul (hv K P F) (hv K P F)) := by
  have h2 := hv_two K P F h10
  have hp : PosE K P (hv K P F) := ⟨hv_nn K P F h10, fun z => h10 (by rw [← h2, z]; lib_ring)⟩
  exact LibSConvRecip.posE_mul K P F hp hp

section A
variable (sgn : R → Bool) (sgn_t : ∀ x, sgn x = true → P.nn x) (sgn_f : ∀ x, sgn x = false → P.nn (K.neg x))

include h10 sgn_t sgn_f in
/-- **Intermediate values of the sine on [a, b] ⊆ [0, 1].** -/
theorem arcsin_ivt (arch : ∀ x, ∃ n, le K P x (castN K n)) (a b t : R) (ha0 : P.nn a) (hab : le K P a b) (hb1 : le K P b K.one)
    (hA : ∀ n, le K P (sn K P F a (n + 1)) (K.add t (K.mul (S16 K) (LibGeomCauchy.pw K (hv K P F) n))))
    (hB : ∀ n, le K P (sub K t (K.mul (S16 K) (LibGeomCauchy.pw K (hv K P F) n))) (sn K P F b (n + 1))) :
    ∃ θ : CR K P, Eqv K P (fun n => sn K P F (θ.1 n) (n + 1)) (constS t) ∧ ∀ n, le K P a (θ.1 n) ∧ le K P (θ.1 n) b := by
  have eN : ∀ n, P.nn (K.mul (S16 K) (LibGeomCauchy.pw K (hv K P F) n)) := fun n =>
    P.nn_mul _ _ (s16_nn K P) (LibGeomCauchy.pw_nn K P (hv_nn K P F h10) n)
  have x0 : ∀ x, le K P a x → P.nn x := fun x hx => by
    have t := P.nn_add _ _ ha0 hx
    rw [show K.add a (sub K x a) = x by unfold sub; lib_ring] at t
    exact t
  refine loc_ivt K P F h10 sgn sgn_t sgn_f (fun n x => sn K P F x (n + 1)) t (S16 K) (K.mul (S16 K) (two K))
    (K.mul (hv K P F) (hv K P F)) a b (s16_nn K P) (P.nn_mul _ _ (s16_nn K P) (LibGeomCauchy.nn_two K P))
    (q4_pos K P F h10) hab ?_ ?_ ?_ hA hB arch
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

end A

end LibArcSinIVT

#print axioms LibArcSinIVT.bS_seg_le
#print axioms LibArcSinIVT.sn_tail
#print axioms LibArcSinIVT.sn_cross
#print axioms LibArcSinIVT.unit_two
#print axioms LibArcSinIVT.q4_pos
#print axioms LibArcSinIVT.arcsin_ivt
#print axioms LibArcSinIVT.le_of_bd
#print axioms LibArcSinIVT.le_add_nn_r
