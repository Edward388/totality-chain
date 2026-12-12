/-
  lib/SnCsAlt.lean — T46 shared library: sharp alternating-series bounds for sine and cosine on 0 ≤ x ≤ 1
  (ordered field, 1 ≠ 0; h = 1/2).
    et_dec2                 0 ≤ x ≤ 1 ⇒ x^{m+2}/(m+2)! ≤ x^m/m!
    et_two                  x²/2! = x² h
    sn_alt_bounds           x − x³/3! ≤ sn x (j+1) ≤ x
    cs_alt_bounds           1 − x² h ≤ cs x (j+1) ≤ 1
    sn_lim_upper, sn_lim_alt   S ≤ x + e,  x − x³/3! − e ≤ S
    cs_lim_upper, cs_lim_alt   C ≤ 1 + e,  1 − x² h − e ≤ C
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CsNearFourth
import lib.EsMonoPos
import lib.ExpLimBound
import lib.ExpMono

namespace LibSnCsAlt
open DetChain LibRing LibCS LibGron LibCauchy LibIVTRoot LibMetricTop LibSeqCont LibExpCauchy LibSConvPoly LibExpBound
  LibLeibnizTest LibSinCosSeries LibExpNearOne2 LibCsNearFourth LibExpLimNearOne

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

include h10 in
theorem et_dec2 {x : R} (hx0 : P.nn x) (hx1 : le K P x K.one) (m : Nat) :
    le K P (et K P F x (m + 2)) (et K P F x m) := by
  have ha := LibExpMono.et_nn K P F h10 hx0 m
  have n1 := LibOF.nn_inv K P F _ (LibOF.nn_castN K P (m + 1)) (castN_ne K P F h10 m)
  have n2 := LibOF.nn_inv K P F _ (LibOF.nn_castN K P (m + 2)) (castN_ne K P F h10 (m + 1))
  have prod := le_mul2 K P (P.nn_mul _ _ hx0 hx0) (P.nn_mul _ _ n1 n2) (le_mul2 K P hx0 hx0 hx1 hx1) (inv_two_le K P F h10 m)
  have e := hv_two K P F h10
  have hq : P.nn (sub K K.one (K.mul (K.mul K.one K.one) (K.mul K.one (hv K P F)))) := by
    rw [show sub K K.one (K.mul (K.mul K.one K.one) (K.mul K.one (hv K P F))) = hv K P F by
      unfold two at e; unfold sub; lib_lc K [e] [K.neg K.one]]
    exact hv_nn K P F h10
  have t := P.nn_mul _ _ ha (P.nn_add _ _ hq prod)
  show P.nn (sub K (et K P F x m) (K.mul (K.mul (K.mul (K.mul (et K P F x m) x) (F.inv (castN K (m + 1)))) x) (F.inv (castN K (m + 2)))))
  rw [show K.mul (et K P F x m) (K.add (sub K K.one (K.mul (K.mul K.one K.one) (K.mul K.one (hv K P F))))
      (sub K (K.mul (K.mul K.one K.one) (K.mul K.one (hv K P F))) (K.mul (K.mul x x) (K.mul (F.inv (castN K (m + 1))) (F.inv (castN K (m + 2)))))))
    = sub K (et K P F x m) (K.mul (K.mul (K.mul (K.mul (et K P F x m) x) (F.inv (castN K (m + 1)))) x) (F.inv (castN K (m + 2)))) by
    unfold sub; lib_ring] at t
  exact t

include h10 in
theorem et_two (x : R) : et K P F x 2 = K.mul (K.mul x x) (hv K P F) := by
  show K.mul (K.mul (K.mul (K.mul K.one x) (F.inv (castN K 1))) x) (F.inv (castN K 2)) = _
  rw [inv_one K P F h10, inv_castN_two K P F]; lib_ring

include h10 in
/-- **x − x³/3! ≤ sn x (j+1) ≤ x** on 0 ≤ x ≤ 1. -/
theorem sn_alt_bounds {x : R} (hx0 : P.nn x) (hx1 : le K P x K.one) (j : Nat) :
    le K P (sn K P F x (j + 1)) x ∧ le K P (sub K x (et K P F x 3)) (sn K P F x (j + 1)) := by
  have tb := tail_bound K P (fun k => et K P F x (2 * k + 1)) (fun k => LibExpMono.et_nn K P F h10 hx0 (2 * k + 1))
    (fun k => et_dec2 K P F h10 hx0 hx1 (2 * k + 1)) j 1
  have hs := alt_shift K (fun k => et K P F x (2 * k + 1)) j 1
  have e1 : sn K P F x (j + 1) = sub K x (tail K (fun k => et K P F x (2 * k + 1)) 1 j) := by
    show alt K (fun k => et K P F x (2 * k + 1)) (j + 1) = _
    rw [show j + 1 = 1 + j from Nat.add_comm j 1, hs]
    show K.add (K.add K.zero (K.mul K.one (K.mul (K.mul K.one x) (F.inv (castN K 1)))))
      (K.mul (K.neg K.one) (tail K (fun k => et K P F x (2 * k + 1)) 1 j)) = _
    rw [inv_one K P F h10]; unfold sub; lib_ring
  rw [e1]
  constructor
  · show P.nn (sub K x (sub K x (tail K (fun k => et K P F x (2 * k + 1)) 1 j)))
    rw [show sub K x (sub K x (tail K (fun k => et K P F x (2 * k + 1)) 1 j)) = tail K (fun k => et K P F x (2 * k + 1)) 1 j by
      unfold sub; lib_ring]
    exact tb.1
  · show P.nn (sub K (sub K x (tail K (fun k => et K P F x (2 * k + 1)) 1 j)) (sub K x (et K P F x 3)))
    rw [show sub K (sub K x (tail K (fun k => et K P F x (2 * k + 1)) 1 j)) (sub K x (et K P F x 3))
      = sub K (et K P F x 3) (tail K (fun k => et K P F x (2 * k + 1)) 1 j) by unfold sub; lib_ring]
    exact tb.2

include h10 in
/-- **1 − x²/2 ≤ cs x (j+1) ≤ 1** on 0 ≤ x ≤ 1. -/
theorem cs_alt_bounds {x : R} (hx0 : P.nn x) (hx1 : le K P x K.one) (j : Nat) :
    le K P (cs K P F x (j + 1)) K.one ∧ le K P (sub K K.one (K.mul (K.mul x x) (hv K P F))) (cs K P F x (j + 1)) := by
  have tb := tail_bound K P (fun k => et K P F x (2 * k)) (fun k => LibExpMono.et_nn K P F h10 hx0 (2 * k))
    (fun k => et_dec2 K P F h10 hx0 hx1 (2 * k)) j 1
  have hs := alt_shift K (fun k => et K P F x (2 * k)) j 1
  have e1 : cs K P F x (j + 1) = sub K K.one (tail K (fun k => et K P F x (2 * k)) 1 j) := by
    show alt K (fun k => et K P F x (2 * k)) (j + 1) = _
    rw [show j + 1 = 1 + j from Nat.add_comm j 1, hs]
    show K.add (K.add K.zero (K.mul K.one K.one)) (K.mul (K.neg K.one) (tail K (fun k => et K P F x (2 * k)) 1 j)) = _
    unfold sub; lib_ring
  have t2 : le K P (tail K (fun k => et K P F x (2 * k)) 1 j) (K.mul (K.mul x x) (hv K P F)) := by
    have q : le K P (tail K (fun k => et K P F x (2 * k)) 1 j) (et K P F x 2) := tb.2
    rw [et_two K P F h10 x] at q
    exact q
  rw [e1]
  constructor
  · show P.nn (sub K K.one (sub K K.one (tail K (fun k => et K P F x (2 * k)) 1 j)))
    rw [show sub K K.one (sub K K.one (tail K (fun k => et K P F x (2 * k)) 1 j)) = tail K (fun k => et K P F x (2 * k)) 1 j by
      unfold sub; lib_ring]
    exact tb.1
  · show P.nn (sub K (sub K K.one (tail K (fun k => et K P F x (2 * k)) 1 j)) (sub K K.one (K.mul (K.mul x x) (hv K P F))))
    rw [show sub K (sub K K.one (tail K (fun k => et K P F x (2 * k)) 1 j)) (sub K K.one (K.mul (K.mul x x) (hv K P F)))
      = sub K (K.mul (K.mul x x) (hv K P F)) (tail K (fun k => et K P F x (2 * k)) 1 j) by unfold sub; lib_ring]
    exact t2

include h10 in
theorem sn_lim_upper {x S : R} (hx0 : P.nn x) (hx1 : le K P x K.one) (hS : SConv K P (kSp K P) (sn K P F x) S) :
    ∀ e, PosE K P e → le K P S (K.add x e) :=
  LibEsMonoPos.lim_le K P F (a := fun n => sn K P F x (n + 1)) (fun n => (sn_alt_bounds K P F h10 hx0 hx1 n).1)
    (sconv_succ K P hS) (sconv_const K P x)

include h10 in
theorem sn_lim_alt {x S : R} (hx0 : P.nn x) (hx1 : le K P x K.one) (hS : SConv K P (kSp K P) (sn K P F x) S) :
    ∀ e, PosE K P e → le K P (sub K (sub K x (et K P F x 3)) e) S :=
  LibExpLimBound.lim_ge K P (a := fun n => sn K P F x (n + 1)) (fun n => (sn_alt_bounds K P F h10 hx0 hx1 n).2)
    (sconv_succ K P hS)

include h10 in
theorem cs_lim_upper {x C : R} (hx0 : P.nn x) (hx1 : le K P x K.one) (hC : SConv K P (kSp K P) (cs K P F x) C) :
    ∀ e, PosE K P e → le K P C (K.add K.one e) :=
  LibEsMonoPos.lim_le K P F (a := fun n => cs K P F x (n + 1)) (fun n => (cs_alt_bounds K P F h10 hx0 hx1 n).1)
    (sconv_succ K P hC) (sconv_const K P K.one)

include h10 in
theorem cs_lim_alt {x C : R} (hx0 : P.nn x) (hx1 : le K P x K.one) (hC : SConv K P (kSp K P) (cs K P F x) C) :
    ∀ e, PosE K P e → le K P (sub K (sub K K.one (K.mul (K.mul x x) (hv K P F))) e) C :=
  LibExpLimBound.lim_ge K P (a := fun n => cs K P F x (n + 1)) (fun n => (cs_alt_bounds K P F h10 hx0 hx1 n).2)
    (sconv_succ K P hC)

end LibSnCsAlt

#print axioms LibSnCsAlt.et_dec2
#print axioms LibSnCsAlt.et_two
#print axioms LibSnCsAlt.sn_alt_bounds
#print axioms LibSnCsAlt.cs_alt_bounds
#print axioms LibSnCsAlt.sn_lim_upper
#print axioms LibSnCsAlt.sn_lim_alt
#print axioms LibSnCsAlt.cs_lim_upper
#print axioms LibSnCsAlt.cs_lim_alt
