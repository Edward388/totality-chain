/-
  lib/CsNearFourth.lean — T46 shared library: fourth-order bound for the cosine near 0, and cos 1 > 0
  (ordered field, 1 ≠ 0; h = 1/2, Q = h⁴, c = ExpBound.cb).
    inv_castN_two           1/2 = h
    inv_four_le             1/(k+1) · 1/(k+2) · 1/(k+3) · 1/(k+4) ≤ h⁴
    et4_close               |x| ≤ d ≤ 1 ⇒ |x^{k+4}/(k+4)!| ≤ d⁴ Q c_k
    cs_split2               cs x (n+2) = (1 − x² h) + Σ_{k<n} (−1)^{k+2} x^{2k+4}/(2k+4)!
    cs_near_fourth          |x| ≤ d ≤ 1 ⇒ |cs x (n+2) − (1 − x²/2)| ≤ 3 d⁴ Q
    cs_lim_fourth           the same for the limit, up to e
    cs_unit_lower           |x| ≤ 1 ⇒ 1 − h − 3 Q − e ≤ C
    unit_const, cs_one_pos  1 − h − 3Q = 5Q, so C ≥ 5/16 − e
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SnNearThird
import lib.CsSnLim
import lib.ExpLimPosNear

namespace LibCsNearFourth
open DetChain LibRing LibCS LibGron LibCauchy LibIVTRoot LibMetricTop LibSeqCont LibExpCauchy LibSConvPoly LibExpBound
  LibLeibnizTest LibSinCosSeries LibExpNearOne2 LibCsSnNearZero LibCsSnCauchy LibSnNearThird LibCsSnLim
  LibExpLimNearOne LibExpLimPosNear

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

theorem inv_castN_two : F.inv (castN K 2) = hv K P F := by
  show F.inv (castN K 2) = F.inv (two K)
  rw [show castN K 2 = two K by show K.add K.one (K.add K.one K.zero) = K.add K.one K.one; lib_ring]

include h10 in
theorem inv_four_le (k : Nat) :
    le K P (K.mul (K.mul (K.mul (F.inv (castN K (k + 1))) (F.inv (castN K (k + 2)))) (F.inv (castN K (k + 3))))
        (F.inv (castN K (k + 4))))
      (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (K.mul (hv K P F) (hv K P F))) := by
  have e := hv_two K P F h10
  have c4 := LibOF.nn_castN K P (k + 4)
  have l4 : le K P (F.inv (castN K (k + 4))) (K.mul (hv K P F) (hv K P F)) := inv_le K P F c4 (castN_ne K P F h10 (k + 3)) (by
    rw [show sub K (K.mul (castN K (k + 4)) (K.mul (hv K P F) (hv K P F))) K.one
        = K.mul (castN K k) (K.mul (hv K P F) (hv K P F)) by
      show sub K (K.mul (K.add K.one (K.add K.one (K.add K.one (K.add K.one (castN K k))))) (K.mul (hv K P F) (hv K P F))) K.one = _
      unfold two at e; unfold sub; lib_lc K [e] [K.add (K.mul (K.add K.one K.one) (hv K P F)) K.one]]
    exact P.nn_mul _ _ (LibOF.nn_castN K P k) (P.nn_mul _ _ (hv_nn K P F h10) (hv_nn K P F h10)))
  have n123 := P.nn_mul _ _ (P.nn_mul _ _ (LibOF.nn_inv K P F _ (LibOF.nn_castN K P (k + 1)) (castN_ne K P F h10 k))
    (LibOF.nn_inv K P F _ (LibOF.nn_castN K P (k + 2)) (castN_ne K P F h10 (k + 1))))
    (LibOF.nn_inv K P F _ (LibOF.nn_castN K P (k + 3)) (castN_ne K P F h10 (k + 2)))
  exact le_mul2 K P n123 (LibOF.nn_inv K P F _ c4 (castN_ne K P F h10 (k + 3))) (inv_three_le K P F h10 k) l4

include h10 in
theorem et4_close {x d : R} (hx : Close K P d x K.zero) (hd1 : le K P d K.one) (k : Nat) :
    Close K P (K.mul (K.mul (K.mul (K.mul (K.mul d d) d) d)
        (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (K.mul (hv K P F) (hv K P F)))) (cb K P F k))
      (et K P F x (k + 4)) K.zero := by
  have hx1 : Close K P K.one x K.zero := close_mono K P hd1 hx
  have n4 := P.nn_mul _ _ (P.nn_mul _ _ (P.nn_mul _ _ (LibOF.nn_inv K P F _ (LibOF.nn_castN K P (k + 1)) (castN_ne K P F h10 k))
    (LibOF.nn_inv K P F _ (LibOF.nn_castN K P (k + 2)) (castN_ne K P F h10 (k + 1))))
    (LibOF.nn_inv K P F _ (LibOF.nn_castN K P (k + 3)) (castN_ne K P F h10 (k + 2))))
    (LibOF.nn_inv K P F _ (LibOF.nn_castN K P (k + 4)) (castN_ne K P F h10 (k + 3)))
  have ii := nn_close K P n4 (inv_four_le K P F h10 k)
  have c := close_mul K P F h10 (close_mul K P F h10 (close_mul K P F h10 (close_mul K P F h10 hx hx) hx) hx)
    (close_mul K P F h10 (et_x_bound K P F h10 hx1 k) ii)
  rw [show K.mul (K.mul (K.mul (K.mul d d) d) d) (K.mul (cb K P F k)
        (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (K.mul (hv K P F) (hv K P F))))
      = K.mul (K.mul (K.mul (K.mul (K.mul d d) d) d)
        (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (K.mul (hv K P F) (hv K P F)))) (cb K P F k) by lib_ring] at c
  show Close K P _ (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (et K P F x k) x) (F.inv (castN K (k + 1)))) x)
    (F.inv (castN K (k + 2)))) x) (F.inv (castN K (k + 3)))) x) (F.inv (castN K (k + 4)))) K.zero
  rw [show K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (et K P F x k) x) (F.inv (castN K (k + 1)))) x)
      (F.inv (castN K (k + 2)))) x) (F.inv (castN K (k + 3)))) x) (F.inv (castN K (k + 4)))
    = K.mul (K.mul (K.mul (K.mul x x) x) x) (K.mul (et K P F x k)
        (K.mul (K.mul (K.mul (F.inv (castN K (k + 1))) (F.inv (castN K (k + 2)))) (F.inv (castN K (k + 3))))
          (F.inv (castN K (k + 4))))) by lib_ring]
  exact c

include h10 in
theorem cs_split2 (x : R) (n : Nat) :
    cs K P F x (n + 2) = K.add (sub K K.one (K.mul (K.mul x x) (hv K P F)))
      (fsum K (fun k => K.mul (sgn K (k + 2)) (et K P F x (2 * k + 4))) n) := by
  rw [cs_split K P F x (n + 1), LibRowsTail.fsum_front K (fun k => K.mul (sgn K (k + 1)) (et K P F x (2 * k + 2))) n]
  show K.add K.one (K.add (K.mul (K.neg K.one) (K.mul (K.mul (K.mul (K.mul K.one x) (F.inv (castN K 1))) x) (F.inv (castN K 2))))
    (fsum K (fun k => K.mul (sgn K (k + 2)) (et K P F x (2 * k + 4))) n)) = _
  rw [inv_one K P F h10, inv_castN_two K P F]; unfold sub; lib_ring

include h10 in
/-- **Fourth-order bound for the cosine partial sums near 0.** -/
theorem cs_near_fourth {x d : R} (hx : Close K P d x K.zero) (hd1 : le K P d K.one) (n : Nat) :
    Close K P (K.mul (K.mul (K.mul (K.mul (K.mul d d) d) d)
        (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (K.mul (hv K P F) (hv K P F)))) (K.add K.one (two K)))
      (cs K P F x (n + 2)) (sub K K.one (K.mul (K.mul x x) (hv K P F))) := by
  have hdn := LibSinCosLip.d_nn K P F h10 hx
  have hv0 := hv_nn K P F h10
  have hD : P.nn (K.mul (K.mul (K.mul (K.mul d d) d) d)
      (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (K.mul (hv K P F) (hv K P F)))) :=
    P.nn_mul _ _ (P.nn_mul _ _ (P.nn_mul _ _ (P.nn_mul _ _ hdn hdn) hdn) hdn)
      (P.nn_mul _ _ (P.nn_mul _ _ (P.nn_mul _ _ (LibOF.nn_one K P) hv0) hv0) (P.nn_mul _ _ hv0 hv0))
  have s := LibSinCosSeries.fsum_close K P (fun k => K.mul (sgn K (k + 2)) (et K P F x (2 * k + 4)))
    (fun k => K.mul (K.mul (K.mul (K.mul (K.mul d d) d) d)
      (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (K.mul (hv K P F) (hv K P F)))) (cb K P F (2 * k)))
    (fun k => sgn_close K P (et4_close K P F h10 hx hd1 (2 * k)) (k + 2)) n
  rw [LibSeriesLin.fsum_smul K _ (fun k => cb K P F (2 * k)) n] at s
  have s2 := close_mono K P (le_mul_left K P hD (le_trans K P (fsum_even_le K P (cb K P F) (cb_nn K P F h10) n).1
    (fsum_cb_le K P F h10 (2 * n)))) s
  apply close_of_sub K P
  rw [cs_split2 K P F h10 x n, show sub K (K.add (sub K K.one (K.mul (K.mul x x) (hv K P F)))
      (fsum K (fun k => K.mul (sgn K (k + 2)) (et K P F x (2 * k + 4))) n)) (sub K K.one (K.mul (K.mul x x) (hv K P F)))
    = fsum K (fun k => K.mul (sgn K (k + 2)) (et K P F x (2 * k + 4))) n by unfold sub; lib_ring]
  exact s2

include h10 in
theorem cs_lim_fourth {x d C : R} (hx : Close K P d x K.zero) (hd1 : le K P d K.one)
    (hC : SConv K P (kSp K P) (cs K P F x) C) :
    ∀ e, PosE K P e → Close K P
      (K.add (K.mul (K.mul (K.mul (K.mul (K.mul d d) d) d)
        (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (K.mul (hv K P F) (hv K P F)))) (K.add K.one (two K))) e)
      C (sub K K.one (K.mul (K.mul x x) (hv K P F))) :=
  lim_close K P F (a := fun n => cs K P F x (n + 2)) (fun n => cs_near_fourth K P F h10 hx hd1 n)
    (sconv_succ K P (sconv_succ K P hC)) (sconv_const K P _)

include h10 in
theorem cs_unit_lower {x C : R} (hx : Close K P K.one x K.zero) (hC : SConv K P (kSp K P) (cs K P F x) C) :
    ∀ e, PosE K P e → le K P (sub K (sub K (sub K K.one (hv K P F))
      (K.mul (K.mul (K.mul (K.mul (K.mul K.one K.one) K.one) K.one)
        (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (K.mul (hv K P F) (hv K P F)))) (K.add K.one (two K)))) e) C := by
  intro e he
  have r : le K P K.one K.one := by
    show P.nn (sub K K.one K.one); rw [show sub K K.one K.one = K.zero by unfold sub; lib_ring]; exact P.nn_zero
  have t := lower_of_close K P (cs_lim_fourth K P F h10 hx r hC e he)
  have k := P.nn_mul _ _ (close_mul K P F h10 hx hx).1 (hv_nn K P F h10)
  have u := P.nn_add _ _ t k
  rw [show K.add (sub K C (sub K (sub K K.one (K.mul (K.mul x x) (hv K P F)))
      (K.add (K.mul (K.mul (K.mul (K.mul (K.mul K.one K.one) K.one) K.one)
        (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (K.mul (hv K P F) (hv K P F)))) (K.add K.one (two K))) e)))
      (K.mul (sub K (K.mul K.one K.one) (sub K (K.mul x x) K.zero)) (hv K P F))
    = sub K C (sub K (sub K (sub K K.one (hv K P F))
      (K.mul (K.mul (K.mul (K.mul (K.mul K.one K.one) K.one) K.one)
        (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (K.mul (hv K P F) (hv K P F)))) (K.add K.one (two K)))) e) by
    unfold sub; lib_ring] at u
  exact u

include h10 in
theorem unit_const :
    sub K (sub K K.one (hv K P F))
      (K.mul (K.mul (K.mul (K.mul (K.mul K.one K.one) K.one) K.one)
        (K.mul (K.mul (K.mul K.one (hv K P F)) (hv K P F)) (K.mul (hv K P F) (hv K P F)))) (K.add K.one (two K)))
    = K.mul (K.add K.one (K.add (two K) (two K))) (K.mul (K.mul (hv K P F) (hv K P F)) (K.mul (hv K P F) (hv K P F))) := by
  have e := hv_two K P F h10
  unfold two at e ⊢; unfold sub
  lib_lc K [e] [K.neg (K.add (K.add (K.add (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one))
    (K.mul (K.mul (hv K P F) (hv K P F)) (hv K P F))) (K.mul (K.add K.one K.one) (K.mul (hv K P F) (hv K P F)))) (hv K P F)) K.one)]

include h10 in
/-- **cos x ≥ 5/16 on |x| ≤ 1** (up to e); in particular cos 1 > 0. -/
theorem cs_one_pos {x C : R} (hx : Close K P K.one x K.zero) (hC : SConv K P (kSp K P) (cs K P F x) C) :
    ∀ e, PosE K P e → le K P (sub K (K.mul (K.add K.one (K.add (two K) (two K)))
      (K.mul (K.mul (hv K P F) (hv K P F)) (K.mul (hv K P F) (hv K P F)))) e) C := by
  intro e he
  have t := cs_unit_lower K P F h10 hx hC e he
  rw [unit_const K P F h10] at t
  exact t

end LibCsNearFourth

#print axioms LibCsNearFourth.inv_castN_two
#print axioms LibCsNearFourth.inv_four_le
#print axioms LibCsNearFourth.et4_close
#print axioms LibCsNearFourth.cs_split2
#print axioms LibCsNearFourth.cs_near_fourth
#print axioms LibCsNearFourth.cs_lim_fourth
#print axioms LibCsNearFourth.cs_unit_lower
#print axioms LibCsNearFourth.unit_const
#print axioms LibCsNearFourth.cs_one_pos
