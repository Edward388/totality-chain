/-
  lib/SnNearThird.lean — T46 shared library: third-order bound for the sine partial sums near 0
  (ordered field, 1 ≠ 0; h = 1/2, c = ExpBound.cb).
    inv_three_le            1/(k+1) · 1/(k+2) · 1/(k+3) ≤ h²
    et3_close               |x| ≤ d ≤ 1 ⇒ |x^{k+3}/(k+3)!| ≤ d³ h² c_k
    sn_near_third           |x| ≤ d ≤ 1 ⇒ |sn x (n+1) − x| ≤ (3/4) d³
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CsSnNearZero

namespace LibSnNearThird
open DetChain LibRing LibCS LibGron LibCauchy LibIVTRoot LibExpCauchy LibSConvPoly LibExpBound LibLeibnizTest
  LibSinCosSeries LibExpNearOne2 LibCsSnNearZero LibCsSnCauchy

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

include h10 in
theorem inv_three_le (k : Nat) :
    le K P (K.mul (K.mul (F.inv (castN K (k + 1))) (F.inv (castN K (k + 2)))) (F.inv (castN K (k + 3))))
      (K.mul (K.mul K.one (hv K P F)) (hv K P F)) := by
  have e := hv_two K P F h10
  have c3 := LibOF.nn_castN K P (k + 3)
  have l3 : le K P (F.inv (castN K (k + 3))) (hv K P F) := inv_le K P F c3 (castN_ne K P F h10 (k + 2)) (by
    rw [show sub K (K.mul (castN K (k + 3)) (hv K P F)) K.one = K.add (hv K P F) (K.mul (castN K k) (hv K P F)) by
      show sub K (K.mul (K.add K.one (K.add K.one (K.add K.one (castN K k)))) (hv K P F)) K.one = _
      unfold two at e; unfold sub; lib_lc K [e] [K.one]]
    exact P.nn_add _ _ (hv_nn K P F h10) (P.nn_mul _ _ (LibOF.nn_castN K P k) (hv_nn K P F h10)))
  have n12 := P.nn_mul _ _ (LibOF.nn_inv K P F _ (LibOF.nn_castN K P (k + 1)) (castN_ne K P F h10 k))
    (LibOF.nn_inv K P F _ (LibOF.nn_castN K P (k + 2)) (castN_ne K P F h10 (k + 1)))
  exact le_mul2 K P n12 (LibOF.nn_inv K P F _ c3 (castN_ne K P F h10 (k + 2))) (inv_two_le K P F h10 k) l3

include h10 in
theorem et3_close {x d : R} (hx : Close K P d x K.zero) (hd1 : le K P d K.one) (k : Nat) :
    Close K P (K.mul (K.mul (K.mul (K.mul d d) d) (K.mul (K.mul K.one (hv K P F)) (hv K P F))) (cb K P F k))
      (et K P F x (k + 3)) K.zero := by
  have hx1 : Close K P K.one x K.zero := close_mono K P hd1 hx
  have n3 := P.nn_mul _ _ (P.nn_mul _ _ (LibOF.nn_inv K P F _ (LibOF.nn_castN K P (k + 1)) (castN_ne K P F h10 k))
    (LibOF.nn_inv K P F _ (LibOF.nn_castN K P (k + 2)) (castN_ne K P F h10 (k + 1))))
    (LibOF.nn_inv K P F _ (LibOF.nn_castN K P (k + 3)) (castN_ne K P F h10 (k + 2)))
  have ii := nn_close K P n3 (inv_three_le K P F h10 k)
  have c := close_mul K P F h10 (close_mul K P F h10 (close_mul K P F h10 hx hx) hx)
    (close_mul K P F h10 (et_x_bound K P F h10 hx1 k) ii)
  rw [show K.mul (K.mul (K.mul d d) d) (K.mul (cb K P F k) (K.mul (K.mul K.one (hv K P F)) (hv K P F)))
      = K.mul (K.mul (K.mul (K.mul d d) d) (K.mul (K.mul K.one (hv K P F)) (hv K P F))) (cb K P F k) by lib_ring] at c
  show Close K P _ (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (et K P F x k) x) (F.inv (castN K (k + 1)))) x)
    (F.inv (castN K (k + 2)))) x) (F.inv (castN K (k + 3)))) K.zero
  rw [show K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (et K P F x k) x) (F.inv (castN K (k + 1)))) x)
      (F.inv (castN K (k + 2)))) x) (F.inv (castN K (k + 3)))
    = K.mul (K.mul (K.mul x x) x) (K.mul (et K P F x k)
        (K.mul (K.mul (F.inv (castN K (k + 1))) (F.inv (castN K (k + 2)))) (F.inv (castN K (k + 3))))) by lib_ring]
  exact c

include h10 in
/-- **Third-order bound for the sine partial sums near 0.** -/
theorem sn_near_third {x d : R} (hx : Close K P d x K.zero) (hd1 : le K P d K.one) (n : Nat) :
    Close K P (K.mul (K.mul (K.mul (K.mul d d) d) (K.mul (K.mul K.one (hv K P F)) (hv K P F))) (K.add K.one (two K)))
      (sn K P F x (n + 1)) x := by
  have hdn := LibSinCosLip.d_nn K P F h10 hx
  have hD : P.nn (K.mul (K.mul (K.mul d d) d) (K.mul (K.mul K.one (hv K P F)) (hv K P F))) :=
    P.nn_mul _ _ (P.nn_mul _ _ (P.nn_mul _ _ hdn hdn) hdn)
      (P.nn_mul _ _ (P.nn_mul _ _ (LibOF.nn_one K P) (hv_nn K P F h10)) (hv_nn K P F h10))
  have s := LibSinCosSeries.fsum_close K P (fun k => K.mul (sgn K (k + 1)) (et K P F x ((2 * k + 1) + 2)))
    (fun k => K.mul (K.mul (K.mul (K.mul d d) d) (K.mul (K.mul K.one (hv K P F)) (hv K P F))) (cb K P F (2 * k)))
    (fun k => sgn_close K P (et3_close K P F h10 hx hd1 (2 * k)) (k + 1)) n
  rw [LibSeriesLin.fsum_smul K _ (fun k => cb K P F (2 * k)) n] at s
  have s2 := close_mono K P (le_mul_left K P hD (le_trans K P (fsum_even_le K P (cb K P F) (cb_nn K P F h10) n).1
    (fsum_cb_le K P F h10 (2 * n)))) s
  apply close_of_sub K P
  rw [sn_split K P F h10 x n, show sub K (K.add x (fsum K (fun k => K.mul (sgn K (k + 1)) (et K P F x ((2 * k + 1) + 2))) n)) x
    = fsum K (fun k => K.mul (sgn K (k + 1)) (et K P F x ((2 * k + 1) + 2))) n by unfold sub; lib_ring]
  exact s2

end LibSnNearThird

#print axioms LibSnNearThird.inv_three_le
#print axioms LibSnNearThird.et3_close
#print axioms LibSnNearThird.sn_near_third
