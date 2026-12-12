/-
  lib/SnLowerOneTwo.lean — T46 shared library: sin x ≥ 2/3 on [1, 2] (Archimedean ordered field, 1 ≠ 0; i3 = 1/3).
    xinv_le                 0 ≤ x ≤ k + 1 ⇒ x / (k + 1) ≤ 1
    et_dec_two              0 ≤ x ≤ 2 ⇒ x^{m+3}/(m+3)! ≤ x^{m+1}/(m+1)!
    sn_ge_cubic             0 ≤ x ≤ 2 ⇒ x − x³/6 ≤ sn x (j + 2)
    cubic_ge                1 ≤ x ≤ 2 ⇒ 2/3 ≤ x − x³/6      (6x − x³ − 4 = (2 − x)(x² + 2x − 2))
    sn_lower12              1 ≤ x ≤ 2 ⇒ 2/3 ≤ sn x (j + 2)
    sn_lim_lower12          sn x n → S ⇒ 2/3 − e ≤ S
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SnCsAlt
import lib.SnMono
import lib.CsNearFourth
import lib.ExpNearOne2
import lib.ExpLimBound
import lib.SConvSubseq

namespace LibSnLowerOneTwo
open DetChain LibRing LibCS LibGron LibCauchy LibIVTRoot LibMetricTop LibSeqCont LibExpCauchy LibSConvPoly LibExpBound
  LibLeibnizTest LibSinCosSeries LibSnCsAlt

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

/-- One third. -/
def i3 : R := F.inv (castN K 3)

include h10 in
theorem xinv_le {x : R} (k : Nat) (hx : le K P x (castN K (k + 1))) : le K P (K.mul x (F.inv (castN K (k + 1)))) K.one := by
  have hi := F.mul_inv _ (castN_ne K P F h10 k)
  have t := P.nn_mul _ _ (LibOF.nn_inv K P F _ (LibOF.nn_castN K P (k + 1)) (castN_ne K P F h10 k)) hx
  show P.nn (sub K K.one (K.mul x (F.inv (castN K (k + 1)))))
  rw [show K.mul (F.inv (castN K (k + 1))) (sub K (castN K (k + 1)) x) = sub K K.one (K.mul x (F.inv (castN K (k + 1)))) by
    unfold sub; lib_lc K [hi] [K.one]] at t
  exact t

theorem two_le_cast (m : Nat) : le K P (two K) (castN K (m + 2)) := by
  show P.nn (sub K (K.add K.one (K.add K.one (castN K m))) (two K))
  rw [show sub K (K.add K.one (K.add K.one (castN K m))) (two K) = castN K m by unfold two sub; lib_ring]
  exact LibOF.nn_castN K P m

include h10 in
theorem et_dec_two {x : R} (hx0 : P.nn x) (hx2 : le K P x (two K)) (m : Nat) :
    le K P (et K P F x (m + 3)) (et K P F x (m + 1)) := by
  have a := xinv_le K P F h10 (m + 1) (le_trans K P hx2 (two_le_cast K P m))
  have b := xinv_le K P F h10 (m + 2) (le_trans K P hx2 (le_trans K P (two_le_cast K P m) (by
    show P.nn (sub K (K.add K.one (castN K (m + 2))) (castN K (m + 2)))
    rw [show sub K (K.add K.one (castN K (m + 2))) (castN K (m + 2)) = K.one by unfold sub; lib_ring]
    exact LibOF.nn_one K P)))
  have na := P.nn_mul _ _ hx0 (LibOF.nn_inv K P F _ (LibOF.nn_castN K P (m + 2)) (castN_ne K P F h10 (m + 1)))
  have nb := P.nn_mul _ _ hx0 (LibOF.nn_inv K P F _ (LibOF.nn_castN K P (m + 3)) (castN_ne K P F h10 (m + 2)))
  have q := le_mul2 K P na nb a b
  have t := P.nn_mul _ _ (LibExpMono.et_nn K P F h10 hx0 (m + 1)) q
  show P.nn (sub K (et K P F x (m + 1)) (K.mul (K.mul (K.mul (K.mul (et K P F x (m + 1)) x) (F.inv (castN K (m + 2)))) x)
    (F.inv (castN K (m + 3)))))
  rw [show K.mul (et K P F x (m + 1)) (sub K (K.mul K.one K.one) (K.mul (K.mul x (F.inv (castN K (m + 2)))) (K.mul x (F.inv (castN K (m + 3))))))
    = sub K (et K P F x (m + 1)) (K.mul (K.mul (K.mul (K.mul (et K P F x (m + 1)) x) (F.inv (castN K (m + 2)))) x)
      (F.inv (castN K (m + 3)))) by unfold sub; lib_ring] at t
  exact t

include h10 in
theorem sn_ge_cubic {x : R} (hx0 : P.nn x) (hx2 : le K P x (two K)) (j : Nat) :
    le K P (sub K x (et K P F x 3)) (sn K P F x (j + 2)) := by
  have tb := tail_bound K P (fun k => et K P F x (2 * k + 1)) (fun k => LibExpMono.et_nn K P F h10 hx0 (2 * k + 1))
    (fun k => et_dec_two K P F h10 hx0 hx2 (2 * k)) j 2
  have hs := alt_shift K (fun k => et K P F x (2 * k + 1)) j 2
  have e1 : sn K P F x (j + 2) = K.add (sub K x (et K P F x 3)) (tail K (fun k => et K P F x (2 * k + 1)) 2 j) := by
    show alt K (fun k => et K P F x (2 * k + 1)) (j + 2) = _
    rw [show j + 2 = 2 + j from Nat.add_comm j 2, hs]
    show K.add (K.add (K.add K.zero (K.mul K.one (K.mul (K.mul K.one x) (F.inv (castN K 1)))))
      (K.mul (K.neg K.one) (et K P F x 3))) (K.mul (K.neg (K.neg K.one)) (tail K (fun k => et K P F x (2 * k + 1)) 2 j)) = _
    rw [LibExpNearOne2.inv_one K P F h10]; unfold sub; lib_ring
  rw [e1]
  show P.nn (sub K (K.add (sub K x (et K P F x 3)) (tail K (fun k => et K P F x (2 * k + 1)) 2 j)) (sub K x (et K P F x 3)))
  rw [show sub K (K.add (sub K x (et K P F x 3)) (tail K (fun k => et K P F x (2 * k + 1)) 2 j)) (sub K x (et K P F x 3))
    = tail K (fun k => et K P F x (2 * k + 1)) 2 j by unfold sub; lib_ring]
  exact tb.1

include h10 in
theorem cubic_ge {x : R} (hx1 : le K P K.one x) (hx2 : le K P x (two K)) :
    le K P (K.mul (two K) (i3 K P F)) (sub K x (et K P F x 3)) := by
  have e := hv_two K P F h10
  have hi : K.mul (K.add K.one (K.add K.one (K.add K.one K.zero))) (F.inv (castN K 3)) = K.one := F.mul_inv _ (castN_ne K P F h10 2)
  have n3 : P.nn (i3 K P F) := LibOF.nn_inv K P F _ (LibOF.nn_castN K P 3) (castN_ne K P F h10 2)
  have hQ : P.nn (K.add (K.add (K.mul (sub K x K.one) (sub K x K.one)) (K.mul (K.add (two K) (two K)) (sub K x K.one))) K.one) :=
    P.nn_add _ _ (P.nn_add _ _ (P.nn_sq _) (P.nn_mul _ _ (P.nn_add _ _ (LibGeomCauchy.nn_two K P) (LibGeomCauchy.nn_two K P)) hx1))
      (LibOF.nn_one K P)
  have t := P.nn_mul _ _ (P.nn_mul _ _ (P.nn_mul _ _ (hv_nn K P F h10) n3) hx2) hQ
  have e3 : et K P F x 3 = K.mul (K.mul (K.mul (K.mul x x) (hv K P F)) x) (i3 K P F) := by
    show K.mul (K.mul (et K P F x 2) x) (F.inv (castN K 3)) = _
    rw [et_two K P F h10]; rfl
  show P.nn (sub K (sub K x (et K P F x 3)) (K.mul (two K) (i3 K P F)))
  rw [e3]
  unfold i3 at t ⊢
  rw [show K.mul (K.mul (K.mul (hv K P F) (F.inv (castN K 3))) (sub K (two K) x))
      (K.add (K.add (K.mul (sub K x K.one) (sub K x K.one)) (K.mul (K.add (two K) (two K)) (sub K x K.one))) K.one)
    = sub K (sub K x (K.mul (K.mul (K.mul (K.mul x x) (hv K P F)) x) (F.inv (castN K 3)))) (K.mul (two K) (F.inv (castN K 3))) by
    unfold two at e ⊢; unfold sub
    lib_lc K [e, hi] [K.add (K.mul (K.add (K.add K.one K.one) K.one) (K.mul x (F.inv (castN K 3)))) (K.neg (K.mul (K.add K.one K.one) (F.inv (castN K 3)))), x]] at t
  exact t

include h10 in
/-- **sin x ≥ 2/3 on [1, 2]** (partial sums from index 2). -/
theorem sn_lower12 {x : R} (hx1 : le K P K.one x) (hx2 : le K P x (two K)) (j : Nat) :
    le K P (K.mul (two K) (i3 K P F)) (sn K P F x (j + 2)) :=
  le_trans K P (cubic_ge K P F h10 hx1 hx2)
    (sn_ge_cubic K P F h10 (P.nn_add _ _ (by
      show P.nn (sub K x K.one); exact hx1) (LibOF.nn_one K P) |> fun h => by
        rw [show K.add (sub K x K.one) K.one = x by unfold sub; lib_ring] at h; exact h) hx2 j)

include h10 in
/-- **The sine limit is at least 2/3 on [1, 2].** -/
theorem sn_lim_lower12 {x S : R} (hx1 : le K P K.one x) (hx2 : le K P x (two K)) (hS : SConv K P (kSp K P) (sn K P F x) S) :
    ∀ e, PosE K P e → le K P (sub K (K.mul (two K) (i3 K P F)) e) S :=
  LibExpLimBound.lim_ge K P (a := fun n => sn K P F x (n + 2))
    (fun n => sn_lower12 K P F h10 hx1 hx2 n) (LibSConvSubseq.sconv_shift K P (kSp K P) 2 hS)

end LibSnLowerOneTwo

#print axioms LibSnLowerOneTwo.xinv_le
#print axioms LibSnLowerOneTwo.two_le_cast
#print axioms LibSnLowerOneTwo.et_dec_two
#print axioms LibSnLowerOneTwo.sn_ge_cubic
#print axioms LibSnLowerOneTwo.cubic_ge
#print axioms LibSnLowerOneTwo.sn_lower12
#print axioms LibSnLowerOneTwo.sn_lim_lower12
