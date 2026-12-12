/-
  lib/CsDecrFun.lean — T46 shared library: for limit functions Cf (cosine, on [0, 2]) and Sf (sine, on [0, 1]),
  the cosine decreases at rate ≥ 3/32 on [1, 2], and approximate zeros there are close
  (Archimedean ordered field, 1 ≠ 0; h = 1/2, q3 = 3/4).
    cs_decr_fun             1 ≤ x ≤ y ≤ 2, e ≤ 1 ⇒ Cf x − Cf y ≥ h² ((y − x) h) q3 − 16 e
    zeros_close             1 ≤ x ≤ y ≤ 2, |Cf x|, |Cf y| ≤ a, e ≤ 1 ⇒ h² ((y − x) h) q3 ≤ 2a + 16 e
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CsDecr12

namespace LibCsDecrFun
open DetChain LibRing LibCS LibGron LibCauchy LibIVTRoot LibMetricTop LibSeqCont LibSinCosSeries LibCsDecr12 LibEtBound2

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

include h10 in
/-- **The cosine limit function decreases at rate ≥ 3/32 on [1, 2].** -/
theorem cs_decr_fun (arch : ∀ x, ∃ n, le K P x (castN K n)) (Cf Sf : R → R)
    (hC : ∀ x, P.nn x → le K P x (two K) → SConv K P (kSp K P) (cs K P F x) (Cf x))
    (hS : ∀ x, P.nn x → le K P x K.one → SConv K P (kSp K P) (sn K P F x) (Sf x))
    {x y : R} (hx1 : le K P K.one x) (hxy : le K P x y) (hy2 : le K P y (two K)) :
    ∀ e, PosE K P e → le K P e K.one →
      le K P (sub K (K.mul (K.mul (hv K P F) (hv K P F)) (K.mul (K.mul (sub K y x) (hv K P F)) (q3 K P F))) (K.mul (S16 K) e))
        (sub K (Cf x) (Cf y)) := by
  intro e he he1
  have E := hv_two K P F h10
  have hv0 := hv_nn K P F h10
  have ea : K.add (sub K (K.mul (K.add x y) (hv K P F)) K.one) (K.neg (K.mul (sub K y x) (hv K P F))) = sub K x K.one := by
    unfold two at E; unfold sub; lib_lc K [E] [x]
  have eb : K.add (sub K (K.mul (K.add x y) (hv K P F)) K.one) (K.mul (sub K y x) (hv K P F)) = sub K y K.one := by
    unfold two at E; unfold sub; lib_lc K [E] [y]
  have ex : K.add K.one (sub K x K.one) = x := by unfold sub; lib_ring
  have ey : K.add K.one (sub K y K.one) = y := by unfold sub; lib_ring
  have hy1 : le K P K.one y := le_trans K P hx1 hxy
  have ya : le K P (sub K y K.one) K.one := by
    show P.nn (sub K K.one (sub K y K.one))
    rw [show sub K K.one (sub K y K.one) = sub K (two K) y by unfold two sub; lib_ring]; exact hy2
  have xa : le K P (sub K x K.one) (sub K y K.one) := by
    show P.nn (sub K (sub K y K.one) (sub K x K.one))
    rw [show sub K (sub K y K.one) (sub K x K.one) = sub K y x by unfold sub; lib_ring]; exact hxy
  have hd0 : P.nn (K.mul (sub K y x) (hv K P F)) := P.nn_mul _ _ hxy hv0
  have hdm : le K P (K.mul (sub K y x) (hv K P F)) (sub K (K.mul (K.add x y) (hv K P F)) K.one) := by
    show P.nn (sub K (sub K (K.mul (K.add x y) (hv K P F)) K.one) (K.mul (sub K y x) (hv K P F)))
    rw [show sub K (sub K (K.mul (K.add x y) (hv K P F)) K.one) (K.mul (sub K y x) (hv K P F)) = sub K x K.one by
      unfold two at E; unfold sub; lib_lc K [E] [x]]
    exact hx1
  have hb1 : le K P (K.add (sub K (K.mul (K.add x y) (hv K P F)) K.one) (K.mul (sub K y x) (hv K P F))) K.one := by
    rw [eb]; exact ya
  have hm0 : P.nn (sub K (K.mul (K.add x y) (hv K P F)) K.one) := nn_of_le K P hdm hd0
  have hm1 : le K P (sub K (K.mul (K.add x y) (hv K P F)) K.one) K.one :=
    le_trans K P (by
      show P.nn (sub K (K.add (sub K (K.mul (K.add x y) (hv K P F)) K.one) (K.mul (sub K y x) (hv K P F))) (sub K (K.mul (K.add x y) (hv K P F)) K.one))
      rw [show sub K (K.add (sub K (K.mul (K.add x y) (hv K P F)) K.one) (K.mul (sub K y x) (hv K P F))) (sub K (K.mul (K.add x y) (hv K P F)) K.one)
        = K.mul (sub K y x) (hv K P F) by unfold sub; lib_ring]
      exact hd0) hb1
  have hd1 : le K P (K.mul (sub K y x) (hv K P F)) K.one := le_trans K P hdm hm1
  have le12 : le K P K.one (two K) := by
    show P.nn (sub K (two K) K.one); rw [show sub K (two K) K.one = K.one by unfold two sub; lib_ring]; exact LibOF.nn_one K P
  have s2 : ∀ z, le K P z K.one → le K P z (two K) := fun z hz => le_trans K P hz le12
  have one0 := LibOF.nn_one K P
  have one1 := LibCsTwoNeg.one_le_one K P
  have ha0 : P.nn (K.add (sub K (K.mul (K.add x y) (hv K P F)) K.one) (K.neg (K.mul (sub K y x) (hv K P F)))) := by rw [ea]; exact hx1
  have ha1 : le K P (K.add (sub K (K.mul (K.add x y) (hv K P F)) K.one) (K.neg (K.mul (sub K y x) (hv K P F)))) K.one := by
    rw [ea]; exact le_trans K P xa ya
  have hb0 : P.nn (K.add (sub K (K.mul (K.add x y) (hv K P F)) K.one) (K.mul (sub K y x) (hv K P F))) := by rw [eb]; exact hy1
  have hCx := hC (K.add K.one (K.add (sub K (K.mul (K.add x y) (hv K P F)) K.one) (K.neg (K.mul (sub K y x) (hv K P F)))))
    (by rw [ea, ex]; exact nn_of_le K P hx1 one0) (by rw [ea, ex]; exact le_trans K P hxy hy2)
  have hCy := hC (K.add K.one (K.add (sub K (K.mul (K.add x y) (hv K P F)) K.one) (K.mul (sub K y x) (hv K P F))))
    (by rw [eb, ey]; exact nn_of_le K P hy1 one0) (by rw [eb, ey]; exact hy2)
  have t := cs_decr12 K P F h10 arch hd0 hdm hb1 (hC K.one one0 le12) (hS K.one one0 one1)
    (hC _ ha0 (s2 _ ha1)) (hS _ ha0 ha1) (hC _ hb0 (s2 _ hb1)) (hS _ hb0 hb1)
    (hC _ hm0 (s2 _ hm1)) (hS _ hm0 hm1) (hC _ hd0 (s2 _ hd1)) (hS _ hd0 hd1) hCx hCy e he he1
  rw [ea, eb, ex, ey] at t
  exact t

include h10 in
/-- **Approximate zeros of the cosine in [1, 2] are close.** -/
theorem zeros_close (arch : ∀ x, ∃ n, le K P x (castN K n)) (Cf Sf : R → R)
    (hC : ∀ x, P.nn x → le K P x (two K) → SConv K P (kSp K P) (cs K P F x) (Cf x))
    (hS : ∀ x, P.nn x → le K P x K.one → SConv K P (kSp K P) (sn K P F x) (Sf x))
    {x y a : R} (hx1 : le K P K.one x) (hxy : le K P x y) (hy2 : le K P y (two K))
    (hax : Close K P a (Cf x) K.zero) (hay : Close K P a (Cf y) K.zero) :
    ∀ e, PosE K P e → le K P e K.one →
      le K P (K.mul (K.mul (hv K P F) (hv K P F)) (K.mul (K.mul (sub K y x) (hv K P F)) (q3 K P F)))
        (K.add (K.add a a) (K.mul (S16 K) e)) := fun e he he1 => by
  have t := cs_decr_fun K P F h10 arch Cf Sf hC hS hx1 hxy hy2 e he he1
  have u := P.nn_add _ _ (P.nn_add _ _ t hax.1) hay.2
  show P.nn (sub K (K.add (K.add a a) (K.mul (S16 K) e))
    (K.mul (K.mul (hv K P F) (hv K P F)) (K.mul (K.mul (sub K y x) (hv K P F)) (q3 K P F))))
  rw [show K.add (K.add (sub K (sub K (Cf x) (Cf y)) (sub K (K.mul (K.mul (hv K P F) (hv K P F))
      (K.mul (K.mul (sub K y x) (hv K P F)) (q3 K P F))) (K.mul (S16 K) e))) (sub K a (sub K (Cf x) K.zero)))
      (sub K a (sub K K.zero (Cf y)))
    = sub K (K.add (K.add a a) (K.mul (S16 K) e))
      (K.mul (K.mul (hv K P F) (hv K P F)) (K.mul (K.mul (sub K y x) (hv K P F)) (q3 K P F))) by unfold sub; lib_ring] at u
  exact u

end LibCsDecrFun

#print axioms LibCsDecrFun.cs_decr_fun
#print axioms LibCsDecrFun.zeros_close
