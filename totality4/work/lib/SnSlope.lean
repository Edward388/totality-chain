/-
  lib/SnSlope.lean — T46 shared library: a slope lower bound for the sine partial sums on [0, 1]
  (ordered field, 1 ≠ 0; agent3 T45C-b5 (R2)). For 0 ≤ y ≤ x ≤ 1 and n ≥ 1:
    inv_one          1/1 = 1
    d1_d3            (x − y)/4 ≤ D_1 − D_3, D_m = x^m/m! − y^m/m!
    sn_slope_partial (x − y)/4 ≤ sn x (n+1) − sn y (n+1)       (alternating-series tail bound)
    sn_slope_lim     sn x → Sx, sn y → Sy ⇒ Sy + (x − y)/4 ≤ Sx + e for every e > 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SnMono
import lib.SConvSubseq
import lib.SConvField

namespace LibSnSlope
open DetChain LibRing LibCS LibGron LibCauchy LibIVTRoot LibMetricTop LibSeqCont LibExpCauchy LibSConvPoly LibExpBound
  LibLeibnizTest LibSinCosSeries LibExpNearOne2 LibSnMono

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

include h10 in
theorem inv_one : F.inv (castN K 1) = K.one := by
  have m : K.mul (K.add K.one K.zero) (F.inv (castN K 1)) = K.one := F.mul_inv (castN K 1) (castN_ne K P F h10 0)
  lib_lc K [m] [K.one]

include h10 in
theorem d1_d3 {x y : R} (hy0 : P.nn y) (hyx : le K P y x) (hx1 : le K P x K.one) :
    le K P (K.mul (K.mul (hv K P F) (hv K P F)) (sub K x y))
      (sub K (sub K (et K P F x 1) (et K P F y 1)) (sub K (et K P F x 3) (et K P F y 3))) := by
  have hx0 : P.nn x := by
    have t := P.nn_add _ _ hy0 hyx
    rw [show K.add y (sub K x y) = x by unfold sub; lib_ring] at t
    exact t
  have hy1 := le_trans K P hyx hx1
  have xx := le_mul2 K P hx0 hx0 hx1 hx1
  have xy := le_mul2 K P hx0 hy0 hx1 hy1
  have yy := le_mul2 K P hy0 hy0 hy1 hy1
  have ii : le K P (K.mul (F.inv (castN K 2)) (F.inv (castN K 3))) (K.mul (hv K P F) (hv K P F)) :=
    le_mul2 K P (LibOF.nn_inv K P F _ (LibOF.nn_castN K P 2) (castN_ne K P F h10 1))
      (LibOF.nn_inv K P F _ (LibOF.nn_castN K P 3) (castN_ne K P F h10 2))
      (inv_le_hv K P F h10 0) (inv_le_hv K P F h10 1)
  have ss : P.nn (K.add (K.add (K.mul x x) (K.mul x y)) (K.mul y y)) :=
    P.nn_add _ _ (P.nn_add _ _ (P.nn_mul _ _ hx0 hx0) (P.nn_mul _ _ hx0 hy0)) (P.nn_mul _ _ hy0 hy0)
  have e := hv_two K P F h10
  unfold two at e
  have t := P.nn_add _ _ (P.nn_mul _ _ (P.nn_mul _ _ hyx ss) ii)
    (P.nn_mul _ _ (P.nn_mul _ _ hyx (P.nn_add _ _ (P.nn_add _ _ xx xy) yy)) (P.nn_mul _ _ (hv_nn K P F h10) (hv_nn K P F h10)))
  show P.nn (sub K (sub K (sub K (K.mul (K.mul K.one x) (F.inv (castN K 1))) (K.mul (K.mul K.one y) (F.inv (castN K 1))))
      (sub K (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one x) (F.inv (castN K 1))) x) (F.inv (castN K 2))) x) (F.inv (castN K 3)))
        (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one y) (F.inv (castN K 1))) y) (F.inv (castN K 2))) y) (F.inv (castN K 3)))))
    (K.mul (K.mul (hv K P F) (hv K P F)) (sub K x y)))
  rw [inv_one K P F h10]
  have q : K.add (K.mul (K.mul (sub K x y) (K.add (K.add (K.mul x x) (K.mul x y)) (K.mul y y)))
        (sub K (K.mul (hv K P F) (hv K P F)) (K.mul (F.inv (castN K 2)) (F.inv (castN K 3)))))
      (K.mul (K.mul (sub K x y) (K.add (K.add (sub K (K.mul K.one K.one) (K.mul x x)) (sub K (K.mul K.one K.one) (K.mul x y)))
        (sub K (K.mul K.one K.one) (K.mul y y)))) (K.mul (hv K P F) (hv K P F)))
    = sub K (sub K (sub K (K.mul (K.mul K.one x) K.one) (K.mul (K.mul K.one y) K.one))
      (sub K (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one x) K.one) x) (F.inv (castN K 2))) x) (F.inv (castN K 3)))
        (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one y) K.one) y) (F.inv (castN K 2))) y) (F.inv (castN K 3)))))
    (K.mul (K.mul (hv K P F) (hv K P F)) (sub K x y)) := by
    unfold sub
    lib_lc K [e] [K.mul (K.add x (K.neg y)) (K.add (K.mul (K.add K.one K.one) (hv K P F)) K.one)]
  rw [← q]; exact t

include h10 in
/-- **Slope lower bound for the sine partial sums.** -/
theorem sn_slope_partial {x y : R} (hy0 : P.nn y) (hyx : le K P y x) (hx1 : le K P x K.one) (n : Nat) :
    le K P (K.mul (K.mul (hv K P F) (hv K P F)) (sub K x y)) (sub K (sn K P F x (n + 1)) (sn K P F y (n + 1))) := by
  have tb := tail_bound K P (fun k => sub K (et K P F x (2 * k + 1)) (et K P F y (2 * k + 1)))
    (fun k => diff_nn K P F h10 hy0 hyx (2 * k)) (fun k => diff_dec K P F h10 hy0 hyx hx1 (2 * k)) n 1
  have hs := alt_shift K (fun k => sub K (et K P F x (2 * k + 1)) (et K P F y (2 * k + 1))) (n + 1) 0
  rw [Nat.zero_add] at hs
  have e1 : sub K (sn K P F x (n + 1)) (sn K P F y (n + 1))
      = alt K (fun k => sub K (et K P F x (2 * k + 1)) (et K P F y (2 * k + 1))) (n + 1) :=
    (LibSnMono.fsum_sgn_sub K (fun k => et K P F x (2 * k + 1)) (fun k => et K P F y (2 * k + 1)) (n + 1)).symm
  rw [e1, hs]
  have d := d1_d3 K P F h10 hy0 hyx hx1
  have tb2 : P.nn (sub K (sub K (et K P F x 3) (et K P F y 3))
      (tail K (fun k => sub K (et K P F x (2 * k + 1)) (et K P F y (2 * k + 1))) 1 n)) := tb.2
  have d' : P.nn (sub K (sub K (sub K (et K P F x 1) (et K P F y 1)) (sub K (et K P F x 3) (et K P F y 3)))
      (K.mul (K.mul (hv K P F) (hv K P F)) (sub K x y))) := d
  show P.nn (sub K (K.add K.zero (K.mul K.one (sub K (sub K (et K P F x 1) (et K P F y 1))
      (tail K (fun k => sub K (et K P F x (2 * k + 1)) (et K P F y (2 * k + 1))) 1 n))))
    (K.mul (K.mul (hv K P F) (hv K P F)) (sub K x y)))
  rw [show sub K (K.add K.zero (K.mul K.one (sub K (sub K (et K P F x 1) (et K P F y 1))
      (tail K (fun k => sub K (et K P F x (2 * k + 1)) (et K P F y (2 * k + 1))) 1 n))))
    (K.mul (K.mul (hv K P F) (hv K P F)) (sub K x y))
    = K.add (sub K (sub K (sub K (et K P F x 1) (et K P F y 1)) (sub K (et K P F x 3) (et K P F y 3)))
      (K.mul (K.mul (hv K P F) (hv K P F)) (sub K x y)))
      (sub K (sub K (et K P F x 3) (et K P F y 3))
        (tail K (fun k => sub K (et K P F x (2 * k + 1)) (et K P F y (2 * k + 1))) 1 n)) by unfold sub; lib_ring]
  exact P.nn_add _ _ d' tb2

include h10 in
/-- **Slope lower bound for the sine (limit).** -/
theorem sn_slope_lim {x y Sx Sy : R} (hy0 : P.nn y) (hyx : le K P y x) (hx1 : le K P x K.one)
    (hSx : SConv K P (kSp K P) (sn K P F x) Sx) (hSy : SConv K P (kSp K P) (sn K P F y) Sy) :
    ∀ e, PosE K P e → le K P (K.add Sy (K.mul (K.mul (hv K P F) (hv K P F)) (sub K x y))) (K.add Sx e) := by
  have ha : SConv K P (kSp K P) (fun n => K.add (sn K P F y (n + 1)) (K.mul (K.mul (hv K P F) (hv K P F)) (sub K x y)))
      (K.add Sy (K.mul (K.mul (hv K P F) (hv K P F)) (sub K x y))) :=
    LibSConvField.sconv_add K P F (LibSConvSubseq.sconv_shift K P (kSp K P) 1 hSy) (LibSeqCont.sconv_const K P (kSp K P) _)
  have hb : SConv K P (kSp K P) (fun n => sn K P F x (n + 1)) Sx := LibSConvSubseq.sconv_shift K P (kSp K P) 1 hSx
  refine LibEsMonoPos.lim_le K P F (fun n => ?_) ha hb
  have t := sn_slope_partial K P F h10 hy0 hyx hx1 n
  show P.nn (sub K (sn K P F x (n + 1)) (K.add (sn K P F y (n + 1)) (K.mul (K.mul (hv K P F) (hv K P F)) (sub K x y))))
  have t' : P.nn (sub K (sub K (sn K P F x (n + 1)) (sn K P F y (n + 1))) (K.mul (K.mul (hv K P F) (hv K P F)) (sub K x y))) := t
  rw [show sub K (sn K P F x (n + 1)) (K.add (sn K P F y (n + 1)) (K.mul (K.mul (hv K P F) (hv K P F)) (sub K x y)))
    = sub K (sub K (sn K P F x (n + 1)) (sn K P F y (n + 1))) (K.mul (K.mul (hv K P F) (hv K P F)) (sub K x y)) by unfold sub; lib_ring]
  exact t'

end LibSnSlope

#print axioms LibSnSlope.inv_one
#print axioms LibSnSlope.d1_d3
#print axioms LibSnSlope.sn_slope_partial
#print axioms LibSnSlope.sn_slope_lim
