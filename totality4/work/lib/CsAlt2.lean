/-
  lib/CsAlt2.lean — T46 shared library: two-term alternating bounds on 0 ≤ x ≤ 1
  (ordered field, 1 ≠ 0; h = 1/2, Q = h⁴).
    et_three_le, et_four_le x³/3! ≤ x³ h²,  x⁴/4! ≤ x⁴ Q
    cs_alt2_upper           cs x (j+2) ≤ 1 − x² h + x⁴ Q
    cs_lim_upper2           C ≤ 1 − x² h + x⁴ Q + e        (cos 1 ≤ 9/16)
    sn_lim_lin              x (1 − h²) − e ≤ S              (sin x ≥ 3x/4)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SnCsAlt

namespace LibCsAlt2
open DetChain LibRing LibCS LibGron LibCauchy LibIVTRoot LibMetricTop LibSeqCont LibExpCauchy LibSConvPoly LibExpBound
  LibLeibnizTest LibSinCosSeries LibExpNearOne2 LibCsNearFourth LibSnNearThird LibSnCsAlt LibExpLimNearOne

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

include h10 in
theorem et_three_le {x : R} (hx0 : P.nn x) :
    le K P (et K P F x 3) (K.mul (K.mul (K.mul x x) x) (K.mul (K.mul K.one (hv K P F)) (hv K P F))) := by
  have t : le K P (K.mul (K.mul (K.mul x x) x) (K.mul (K.mul (F.inv (castN K 1)) (F.inv (castN K 2))) (F.inv (castN K 3))))
      (K.mul (K.mul (K.mul x x) x) (K.mul (K.mul K.one (hv K P F)) (hv K P F))) :=
    le_mul_left K P (P.nn_mul _ _ (P.nn_mul _ _ hx0 hx0) hx0) (inv_three_le K P F h10 0)
  show le K P (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one x) (F.inv (castN K 1))) x) (F.inv (castN K 2))) x)
    (F.inv (castN K 3))) _
  rw [show K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one x) (F.inv (castN K 1))) x) (F.inv (castN K 2))) x) (F.inv (castN K 3))
    = K.mul (K.mul (K.mul x x) x) (K.mul (K.mul (F.inv (castN K 1)) (F.inv (castN K 2))) (F.inv (castN K 3))) by
    lib_ring]
  exact t

include h10 in
theorem et_four_le {x : R} (hx0 : P.nn x) :
    le K P (et K P F x 4) (K.mul (K.mul (K.mul (K.mul x x) x) x)
      (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (K.mul (hv K P F) (hv K P F)))) := by
  have t : le K P (K.mul (K.mul (K.mul (K.mul x x) x) x) (K.mul (K.mul (K.mul (F.inv (castN K 1)) (F.inv (castN K 2)))
      (F.inv (castN K 3))) (F.inv (castN K 4))))
      (K.mul (K.mul (K.mul (K.mul x x) x) x)
        (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (K.mul (hv K P F) (hv K P F)))) :=
    le_mul_left K P (P.nn_mul _ _ (P.nn_mul _ _ (P.nn_mul _ _ hx0 hx0) hx0) hx0) (inv_four_le K P F h10 0)
  show le K P (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one x) (F.inv (castN K 1))) x) (F.inv (castN K 2))) x)
    (F.inv (castN K 3))) x) (F.inv (castN K 4))) _
  rw [show K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one x) (F.inv (castN K 1))) x) (F.inv (castN K 2))) x)
      (F.inv (castN K 3))) x) (F.inv (castN K 4))
    = K.mul (K.mul (K.mul (K.mul x x) x) x) (K.mul (K.mul (K.mul (F.inv (castN K 1)) (F.inv (castN K 2)))
      (F.inv (castN K 3))) (F.inv (castN K 4))) by lib_ring]
  exact t

include h10 in
/-- **cs x (j+2) ≤ 1 − x²/2 + x⁴/16.** -/
theorem cs_alt2_upper {x : R} (hx0 : P.nn x) (hx1 : le K P x K.one) (j : Nat) :
    le K P (cs K P F x (j + 2)) (K.add (sub K K.one (K.mul (K.mul x x) (hv K P F)))
      (K.mul (K.mul (K.mul (K.mul x x) x) x)
        (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (K.mul (hv K P F) (hv K P F))))) := by
  have tb := tail_bound K P (fun k => et K P F x (2 * k)) (fun k => LibExpMono.et_nn K P F h10 hx0 (2 * k))
    (fun k => et_dec2 K P F h10 hx0 hx1 (2 * k)) j 2
  have hs := alt_shift K (fun k => et K P F x (2 * k)) j 2
  have t4 : le K P (tail K (fun k => et K P F x (2 * k)) 2 j) (et K P F x 4) := tb.2
  have u := le_trans K P t4 (et_four_le K P F h10 hx0)
  have e1 : cs K P F x (j + 2) = K.add (sub K K.one (K.mul (K.mul x x) (hv K P F))) (tail K (fun k => et K P F x (2 * k)) 2 j) := by
    show alt K (fun k => et K P F x (2 * k)) (j + 2) = _
    rw [show j + 2 = 2 + j from Nat.add_comm j 2, hs]
    show K.add (K.add (K.add K.zero (K.mul K.one K.one)) (K.mul (K.neg K.one) (et K P F x 2)))
      (K.mul (K.neg (K.neg K.one)) (tail K (fun k => et K P F x (2 * k)) 2 j)) = _
    rw [et_two K P F h10 x]; unfold sub; lib_ring
  rw [e1]
  show P.nn (sub K _ _)
  have q := u
  unfold le at q
  rw [show sub K (K.add (sub K K.one (K.mul (K.mul x x) (hv K P F))) (K.mul (K.mul (K.mul (K.mul x x) x) x)
        (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (K.mul (hv K P F) (hv K P F)))))
      (K.add (sub K K.one (K.mul (K.mul x x) (hv K P F))) (tail K (fun k => et K P F x (2 * k)) 2 j))
    = sub K (K.mul (K.mul (K.mul (K.mul x x) x) x)
        (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (K.mul (hv K P F) (hv K P F))))
      (tail K (fun k => et K P F x (2 * k)) 2 j) by unfold sub; lib_ring]
  exact q

include h10 in
/-- **cos x ≤ 1 − x²/2 + x⁴/16** (up to e); cos 1 ≤ 9/16. -/
theorem cs_lim_upper2 {x C : R} (hx0 : P.nn x) (hx1 : le K P x K.one) (hC : SConv K P (kSp K P) (cs K P F x) C) :
    ∀ e, PosE K P e → le K P C (K.add (K.add (sub K K.one (K.mul (K.mul x x) (hv K P F)))
      (K.mul (K.mul (K.mul (K.mul x x) x) x)
        (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (K.mul (hv K P F) (hv K P F))))) e) :=
  LibEsMonoPos.lim_le K P F (a := fun n => cs K P F x (n + 2)) (fun n => cs_alt2_upper K P F h10 hx0 hx1 n)
    (sconv_succ K P (sconv_succ K P hC)) (sconv_const K P _)

include h10 in
/-- **sin x ≥ 3x/4** on 0 ≤ x ≤ 1 (up to e). -/
theorem sn_lim_lin {x S : R} (hx0 : P.nn x) (hx1 : le K P x K.one) (hS : SConv K P (kSp K P) (sn K P F x) S) :
    ∀ e, PosE K P e → le K P (sub K (K.mul x (sub K K.one (K.mul (K.mul K.one (hv K P F)) (hv K P F)))) e) S := by
  intro e he
  have t := sn_lim_alt K P F h10 hx0 hx1 hS e he
  have u := et_three_le K P F h10 hx0
  have hq : P.nn (K.mul (K.mul K.one (hv K P F)) (hv K P F)) :=
    P.nn_mul _ _ (P.nn_mul _ _ (LibOF.nn_one K P) (hv_nn K P F h10)) (hv_nn K P F h10)
  have xx := le_mul2 K P hx0 hx0 hx1 hx1
  have w := P.nn_mul _ _ (P.nn_mul _ _ xx hx0) hq
  have s := P.nn_add _ _ (P.nn_add _ _ t u) w
  rw [show K.add (K.add (sub K S (sub K (sub K x (et K P F x 3)) e))
      (sub K (K.mul (K.mul (K.mul x x) x) (K.mul (K.mul K.one (hv K P F)) (hv K P F))) (et K P F x 3)))
      (K.mul (K.mul (sub K (K.mul K.one K.one) (K.mul x x)) x) (K.mul (K.mul K.one (hv K P F)) (hv K P F)))
    = sub K S (sub K (K.mul x (sub K K.one (K.mul (K.mul K.one (hv K P F)) (hv K P F)))) e) by unfold sub; lib_ring] at s
  exact s

end LibCsAlt2

#print axioms LibCsAlt2.et_three_le
#print axioms LibCsAlt2.et_four_le
#print axioms LibCsAlt2.cs_alt2_upper
#print axioms LibCsAlt2.cs_lim_upper2
#print axioms LibCsAlt2.sn_lim_lin
