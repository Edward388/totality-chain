/-
  lib/SnLimPos.lean — T46 shared library: the sine limit is at least x/4 on 0 ≤ x ≤ 1, up to any e > 0
  (ordered field, 1 ≠ 0; h = 1/2).
    sn_lim_third            |x| ≤ d ≤ 1, sn x n → S ⇒ |S − x| ≤ (3/4) d³ + e
    sn_lim_pos              0 ≤ x ≤ 1, sn x n → S ⇒ x h² − e ≤ S   (x/4 − e ≤ sin x)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SnNearThird
import lib.ExpLimPosNear
import lib.CsSnLim

namespace LibSnLimPos
open DetChain LibRing LibCS LibGron LibCauchy LibIVTRoot LibMetricTop LibSeqCont LibSinCosSeries LibCsSnLim
  LibExpLimNearOne LibExpLimPosNear LibSnNearThird LibCsSnCauchy LibExpBound

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

include h10 in
theorem sn_lim_third {x d S : R} (hx : Close K P d x K.zero) (hd1 : le K P d K.one)
    (hS : SConv K P (kSp K P) (sn K P F x) S) :
    ∀ e, PosE K P e → Close K P
      (K.add (K.mul (K.mul (K.mul (K.mul d d) d) (K.mul (K.mul K.one (hv K P F)) (hv K P F))) (K.add K.one (two K))) e) S x :=
  lim_close K P F (a := fun n => sn K P F x (n + 1)) (fun n => sn_near_third K P F h10 hx hd1 n)
    (sconv_succ K P hS) (sconv_const K P x)

include h10 in
/-- **sin x ≥ x/4** on 0 ≤ x ≤ 1 (up to e). -/
theorem sn_lim_pos {x S : R} (hx0 : P.nn x) (hx1 : le K P x K.one) (hS : SConv K P (kSp K P) (sn K P F x) S) :
    ∀ e, PosE K P e → le K P (sub K (K.mul (K.mul x (hv K P F)) (hv K P F)) e) S := by
  intro e he
  have r : le K P x x := by
    show P.nn (sub K x x); rw [show sub K x x = K.zero by unfold sub; lib_ring]; exact P.nn_zero
  have t := lower_of_close K P (sn_lim_third K P F h10 (nn_close K P hx0 r) hx1 hS e he)
  have hv0 := hv_nn K P F h10
  have xx : le K P (K.mul x x) (K.mul K.one K.one) := le_mul2 K P hx0 hx0 hx1 hx1
  have k := P.nn_mul _ _ (P.nn_mul _ _ (P.nn_mul _ _ (P.nn_mul _ _ hx0 hv0) hv0) (P.nn_add _ _ (LibOF.nn_one K P)
    (LibGeomCauchy.nn_two K P))) xx
  have q := hv_two K P F h10
  have u := P.nn_add _ _ t k
  rw [show K.add (sub K S (sub K x (K.add (K.mul (K.mul (K.mul (K.mul x x) x) (K.mul (K.mul K.one (hv K P F)) (hv K P F)))
      (K.add K.one (two K))) e)))
      (K.mul (K.mul (K.mul (K.mul x (hv K P F)) (hv K P F)) (K.add K.one (two K))) (sub K (K.mul K.one K.one) (K.mul x x)))
    = sub K S (sub K (K.mul (K.mul x (hv K P F)) (hv K P F)) e) by
    unfold two at q ⊢; unfold sub
    lib_lc K [q] [K.mul x (K.add (K.mul (K.add K.one K.one) (hv K P F)) K.one)]] at u
  exact u

end LibSnLimPos

#print axioms LibSnLimPos.sn_lim_third
#print axioms LibSnLimPos.sn_lim_pos
