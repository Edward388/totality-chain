/-
  lib/SnMono.lean — T46 shared library: the sine is increasing on [0, 1]
  (ordered field, 1 ≠ 0; h = 1/2). For 0 ≤ y ≤ x ≤ 1 and D_m = x^m/m! − y^m/m!:
    inv_le_one, inv_le_hv   1/(k+1) ≤ 1,  1/(k+2) ≤ h
    et_le_prev              y^{k+1}/(k+1)! ≤ y^k/k!
    et_diff_lower           (x − y) y^m/m! ≤ D_{m+1}
    diff_dec                D_{k+3} ≤ D_{k+1}
    fsum_sgn_sub            Σ (−1)^k (a_k − b_k) = Σ (−1)^k a_k − Σ (−1)^k b_k
    sn_mono_partial         sn y n ≤ sn x n   (alternating-series test on D_{2k+1})
    sn_lim_mono             sn y n → Sy, sn x n → Sx ⇒ Sy ≤ Sx + e
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SnCsAlt

namespace LibSnMono
open DetChain LibRing LibCS LibGron LibCauchy LibIVTRoot LibMetricTop LibSeqCont LibExpCauchy LibSConvPoly LibExpBound
  LibLeibnizTest LibSinCosSeries LibExpNearOne2

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

include h10 in
theorem inv_le_one (k : Nat) : le K P (F.inv (castN K (k + 1))) K.one :=
  inv_le K P F (LibOF.nn_castN K P (k + 1)) (castN_ne K P F h10 k) (by
    rw [show sub K (K.mul (castN K (k + 1)) K.one) K.one = castN K k by
      show sub K (K.mul (K.add K.one (castN K k)) K.one) K.one = castN K k; unfold sub; lib_ring]
    exact LibOF.nn_castN K P k)

include h10 in
theorem inv_le_hv (k : Nat) : le K P (F.inv (castN K (k + 2))) (hv K P F) := by
  have e := hv_two K P F h10
  exact inv_le K P F (LibOF.nn_castN K P (k + 2)) (castN_ne K P F h10 (k + 1)) (by
    rw [show sub K (K.mul (castN K (k + 2)) (hv K P F)) K.one = K.mul (castN K k) (hv K P F) by
      show sub K (K.mul (K.add K.one (K.add K.one (castN K k))) (hv K P F)) K.one = K.mul (castN K k) (hv K P F)
      unfold two at e; unfold sub; lib_lc K [e] [K.one]]
    exact P.nn_mul _ _ (LibOF.nn_castN K P k) (hv_nn K P F h10))

include h10 in
theorem et_le_prev {y : R} (hy0 : P.nn y) (hy1 : le K P y K.one) (k : Nat) : le K P (et K P F y (k + 1)) (et K P F y k) := by
  have q := le_mul2 K P hy0 (LibOF.nn_inv K P F _ (LibOF.nn_castN K P (k + 1)) (castN_ne K P F h10 k)) hy1 (inv_le_one K P F h10 k)
  have t := P.nn_mul _ _ (LibExpMono.et_nn K P F h10 hy0 k) q
  show P.nn (sub K (et K P F y k) (K.mul (K.mul (et K P F y k) y) (F.inv (castN K (k + 1)))))
  rw [show K.mul (et K P F y k) (sub K (K.mul K.one K.one) (K.mul y (F.inv (castN K (k + 1)))))
    = sub K (et K P F y k) (K.mul (K.mul (et K P F y k) y) (F.inv (castN K (k + 1)))) by unfold sub; lib_ring] at t
  exact t

include h10 in
theorem et_diff_lower {x y : R} (hy0 : P.nn y) (hyx : le K P y x) : ∀ m,
    le K P (K.mul (sub K x y) (et K P F y m)) (sub K (et K P F x (m + 1)) (et K P F y (m + 1)))
  | 0 => by
    show P.nn (sub K (sub K (K.mul (K.mul K.one x) (F.inv (castN K 1))) (K.mul (K.mul K.one y) (F.inv (castN K 1))))
      (K.mul (sub K x y) K.one))
    rw [inv_one K P F h10, show sub K (sub K (K.mul (K.mul K.one x) K.one) (K.mul (K.mul K.one y) K.one)) (K.mul (sub K x y) K.one)
      = K.zero by unfold sub; lib_ring]
    exact P.nn_zero
  | m + 1 => by
    have ih : le K P (K.mul (sub K x y) (et K P F y m))
        (sub K (et K P F x (m + 1)) (K.mul (K.mul (et K P F y m) y) (F.inv (castN K (m + 1))))) := et_diff_lower hy0 hyx m
    have hx0 : P.nn x := by
      have t := P.nn_add _ _ hy0 hyx
      rw [show K.add y (sub K x y) = x by unfold sub; lib_ring] at t
      exact t
    have m1 : K.mul (castN K (m + 1)) (F.inv (castN K (m + 1))) = K.one := F.mul_inv _ (castN_ne K P F h10 m)
    have m2 : K.mul (castN K (m + 2)) (F.inv (castN K (m + 2))) = K.one := F.mul_inv _ (castN_ne K P F h10 (m + 1))
    have i2 := LibOF.nn_inv K P F _ (LibOF.nn_castN K P (m + 2)) (castN_ne K P F h10 (m + 1))
    have t := P.nn_add _ _ (P.nn_mul _ _ i2 (P.nn_mul _ _ hx0 ih))
      (P.nn_mul _ _ i2 (P.nn_mul _ _ (P.nn_mul _ _ hyx hyx) (LibExpMono.et_nn K P F h10 hy0 m)))
    show P.nn (sub K (sub K (K.mul (K.mul (et K P F x (m + 1)) x) (F.inv (castN K (m + 2))))
      (K.mul (K.mul (K.mul (K.mul (et K P F y m) y) (F.inv (castN K (m + 1)))) y) (F.inv (castN K (m + 2)))))
      (K.mul (sub K x y) (K.mul (K.mul (et K P F y m) y) (F.inv (castN K (m + 1))))))
    rw [show castN K (m + 2) = K.add K.one (castN K (m + 1)) from rfl] at m2 t ⊢
    rw [show K.add (K.mul (F.inv (K.add K.one (castN K (m + 1)))) (K.mul x (sub K (sub K (et K P F x (m + 1))
        (K.mul (K.mul (et K P F y m) y) (F.inv (castN K (m + 1))))) (K.mul (sub K x y) (et K P F y m)))))
        (K.mul (F.inv (K.add K.one (castN K (m + 1)))) (K.mul (K.mul (sub K x y) (sub K x y)) (et K P F y m)))
      = sub K (sub K (K.mul (K.mul (et K P F x (m + 1)) x) (F.inv (K.add K.one (castN K (m + 1)))))
        (K.mul (K.mul (K.mul (K.mul (et K P F y m) y) (F.inv (castN K (m + 1)))) y) (F.inv (K.add K.one (castN K (m + 1))))))
        (K.mul (sub K x y) (K.mul (K.mul (et K P F y m) y) (F.inv (castN K (m + 1))))) by
      unfold sub
      lib_lc K [m1, m2] [K.mul (K.mul (K.mul (K.add x (K.neg y)) (et K P F y m)) y) (F.inv (K.add K.one (castN K (m + 1)))),
        K.neg (K.mul (K.mul (K.mul (K.add x (K.neg y)) (et K P F y m)) y) (F.inv (castN K (m + 1))))]] at t
    exact t

include h10 in
theorem diff_nn {x y : R} (hy0 : P.nn y) (hyx : le K P y x) (m : Nat) :
    P.nn (sub K (et K P F x (m + 1)) (et K P F y (m + 1))) := by
  have t := P.nn_add _ _ (P.nn_mul _ _ hyx (LibExpMono.et_nn K P F h10 hy0 m)) (et_diff_lower K P F h10 hy0 hyx m)
  rw [show K.add (K.mul (sub K x y) (et K P F y m)) (sub K (sub K (et K P F x (m + 1)) (et K P F y (m + 1)))
      (K.mul (sub K x y) (et K P F y m))) = sub K (et K P F x (m + 1)) (et K P F y (m + 1)) by unfold sub; lib_ring] at t
  exact t

include h10 in
/-- **The differences D_m decrease in steps of two.** -/
theorem diff_dec {x y : R} (hy0 : P.nn y) (hyx : le K P y x) (hx1 : le K P x K.one) (k : Nat) :
    le K P (sub K (et K P F x (k + 3)) (et K P F y (k + 3))) (sub K (et K P F x (k + 1)) (et K P F y (k + 1))) := by
  have hx0 : P.nn x := by
    have t := P.nn_add _ _ hy0 hyx
    rw [show K.add y (sub K x y) = x by unfold sub; lib_ring] at t
    exact t
  have hy1 := le_trans K P hyx hx1
  have hv0 := hv_nn K P F h10
  have lD := et_diff_lower K P F h10 hy0 hyx k
  have hD := diff_nn K P F h10 hy0 hyx k
  have hU := LibExpMono.et_nn K P F h10 hy0 (k + 1)
  have xx := le_mul2 K P hx0 hx0 hx1 hx1
  have s2 := le_add2 K P hx1 hy1
  have lU := et_le_prev K P F h10 hy0 hy1 k
  have ii : le K P (K.mul (F.inv (castN K (k + 2))) (F.inv (castN K (k + 3)))) (K.mul (hv K P F) (hv K P F)) :=
    le_mul2 K P (LibOF.nn_inv K P F _ (LibOF.nn_castN K P (k + 2)) (castN_ne K P F h10 (k + 1)))
      (LibOF.nn_inv K P F _ (LibOF.nn_castN K P (k + 3)) (castN_ne K P F h10 (k + 2)))
      (inv_le_hv K P F h10 k) (inv_le_hv K P F h10 (k + 1))
  have hA : P.nn (K.add (K.mul (K.mul x x) (sub K (et K P F x (k + 1)) (et K P F y (k + 1))))
      (K.mul (K.mul (et K P F y (k + 1)) (K.add x y)) (sub K x y))) :=
    P.nn_add _ _ (P.nn_mul _ _ (P.nn_mul _ _ hx0 hx0) hD) (P.nn_mul _ _ (P.nn_mul _ _ hU (P.nn_add _ _ hx0 hy0)) hyx)
  have n1 := P.nn_mul _ _ xx hD
  have n2 := P.nn_mul _ _ s2 (P.nn_mul _ _ hU hyx)
  have n3 := P.nn_mul _ _ (LibGeomCauchy.nn_two K P) (P.nn_mul _ _ lU hyx)
  have n4 := P.nn_mul _ _ (LibGeomCauchy.nn_two K P) lD
  have t := P.nn_add _ _ (P.nn_add _ _ (P.nn_mul _ _ hD (P.nn_mul _ _ hv0 hv0))
    (P.nn_mul _ _ (P.nn_mul _ _ hv0 hv0) (P.nn_add _ _ (P.nn_add _ _ (P.nn_add _ _ n1 n2) n3) n4)))
    (P.nn_mul _ _ hA ii)
  have e := hv_two K P F h10
  show P.nn (sub K (sub K (et K P F x (k + 1)) (et K P F y (k + 1)))
    (sub K (K.mul (K.mul (K.mul (K.mul (et K P F x (k + 1)) x) (F.inv (castN K (k + 2)))) x) (F.inv (castN K (k + 3))))
      (K.mul (K.mul (K.mul (K.mul (et K P F y (k + 1)) y) (F.inv (castN K (k + 2)))) y) (F.inv (castN K (k + 3))))))
  unfold two at e t
  rw [show K.add (K.add (K.mul (sub K (et K P F x (k + 1)) (et K P F y (k + 1))) (K.mul (hv K P F) (hv K P F)))
      (K.mul (K.mul (hv K P F) (hv K P F)) (K.add (K.add (K.add
        (K.mul (sub K (K.mul K.one K.one) (K.mul x x)) (sub K (et K P F x (k + 1)) (et K P F y (k + 1))))
        (K.mul (sub K (K.add K.one K.one) (K.add x y)) (K.mul (et K P F y (k + 1)) (sub K x y))))
        (K.mul (K.add K.one K.one) (K.mul (sub K (et K P F y k) (et K P F y (k + 1))) (sub K x y))))
        (K.mul (K.add K.one K.one) (sub K (sub K (et K P F x (k + 1)) (et K P F y (k + 1))) (K.mul (sub K x y) (et K P F y k)))))))
      (K.mul (K.add (K.mul (K.mul x x) (sub K (et K P F x (k + 1)) (et K P F y (k + 1))))
        (K.mul (K.mul (et K P F y (k + 1)) (K.add x y)) (sub K x y)))
        (sub K (K.mul (hv K P F) (hv K P F)) (K.mul (F.inv (castN K (k + 2))) (F.inv (castN K (k + 3))))))
    = sub K (sub K (et K P F x (k + 1)) (et K P F y (k + 1)))
      (sub K (K.mul (K.mul (K.mul (K.mul (et K P F x (k + 1)) x) (F.inv (castN K (k + 2)))) x) (F.inv (castN K (k + 3))))
        (K.mul (K.mul (K.mul (K.mul (et K P F y (k + 1)) y) (F.inv (castN K (k + 2)))) y) (F.inv (castN K (k + 3))))) by
    unfold sub
    lib_lc K [e] [K.mul (K.add (et K P F x (k + 1)) (K.neg (et K P F y (k + 1)))) (K.add (K.mul (K.add K.one K.one) (hv K P F)) K.one)]] at t
  exact t

theorem fsum_sgn_sub (a b : Nat → R) : ∀ n,
    fsum K (fun k => K.mul (sgn K k) (sub K (a k) (b k))) n
      = sub K (fsum K (fun k => K.mul (sgn K k) (a k)) n) (fsum K (fun k => K.mul (sgn K k) (b k)) n)
  | 0 => by show K.zero = sub K K.zero K.zero; unfold sub; lib_ring
  | n + 1 => by
    show K.add (fsum K (fun k => K.mul (sgn K k) (sub K (a k) (b k))) n) (K.mul (sgn K n) (sub K (a n) (b n)))
      = sub K (K.add (fsum K (fun k => K.mul (sgn K k) (a k)) n) (K.mul (sgn K n) (a n)))
          (K.add (fsum K (fun k => K.mul (sgn K k) (b k)) n) (K.mul (sgn K n) (b n)))
    rw [fsum_sgn_sub a b n]; unfold sub; lib_ring

include h10 in
/-- **The sine partial sums are increasing on [0, 1].** -/
theorem sn_mono_partial {x y : R} (hy0 : P.nn y) (hyx : le K P y x) (hx1 : le K P x K.one) (n : Nat) :
    le K P (sn K P F y n) (sn K P F x n) := by
  have tb := tail_bound K P (fun k => sub K (et K P F x (2 * k + 1)) (et K P F y (2 * k + 1)))
    (fun k => diff_nn K P F h10 hy0 hyx (2 * k)) (fun k => diff_dec K P F h10 hy0 hyx hx1 (2 * k)) n 0
  have hs := alt_shift K (fun k => sub K (et K P F x (2 * k + 1)) (et K P F y (2 * k + 1))) n 0
  rw [Nat.zero_add] at hs
  have e1 : sub K (sn K P F x n) (sn K P F y n) = alt K (fun k => sub K (et K P F x (2 * k + 1)) (et K P F y (2 * k + 1))) n :=
    (fsum_sgn_sub K (fun k => et K P F x (2 * k + 1)) (fun k => et K P F y (2 * k + 1)) n).symm
  show P.nn (sub K (sn K P F x n) (sn K P F y n))
  rw [e1, hs]
  show P.nn (K.add K.zero (K.mul K.one (tail K (fun k => sub K (et K P F x (2 * k + 1)) (et K P F y (2 * k + 1))) 0 n)))
  rw [show K.add K.zero (K.mul K.one (tail K (fun k => sub K (et K P F x (2 * k + 1)) (et K P F y (2 * k + 1))) 0 n))
    = tail K (fun k => sub K (et K P F x (2 * k + 1)) (et K P F y (2 * k + 1))) 0 n by lib_ring]
  exact tb.1

include h10 in
/-- **The sine limit is increasing on [0, 1]** (up to e). -/
theorem sn_lim_mono {x y Sx Sy : R} (hy0 : P.nn y) (hyx : le K P y x) (hx1 : le K P x K.one)
    (hSx : SConv K P (kSp K P) (sn K P F x) Sx) (hSy : SConv K P (kSp K P) (sn K P F y) Sy) :
    ∀ e, PosE K P e → le K P Sy (K.add Sx e) :=
  LibEsMonoPos.lim_le K P F (fun n => sn_mono_partial K P F h10 hy0 hyx hx1 n) hSy hSx

end LibSnMono

#print axioms LibSnMono.inv_le_one
#print axioms LibSnMono.inv_le_hv
#print axioms LibSnMono.et_le_prev
#print axioms LibSnMono.et_diff_lower
#print axioms LibSnMono.diff_nn
#print axioms LibSnMono.diff_dec
#print axioms LibSnMono.fsum_sgn_sub
#print axioms LibSnMono.sn_mono_partial
#print axioms LibSnMono.sn_lim_mono
