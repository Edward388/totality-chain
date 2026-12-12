/-
  ym/ExpSmall — T45C-g1 step 49 (the truncation error goes to zero): over Q, for X ≥ 0 and δ > 0 the terms
  X^k / k! of the exponential series are eventually below δ, with an explicit starting index:
      ∃ N0, ∀ j, 0 ≤ X^{N0+j}/(N0+j)! ≤ δ.
  (Two applications of lib/ExpCauchy.et_tail: from K0 ≥ 2X the terms halve, and K0 + n with 2^n ≥ X^{K0}/(K0! δ)
  (lib/RatArch.rat_arch) brings them below δ.)
    le_of_nn      P.nn (b − a) given as an equation ⇒ a ≤ b
    et_nn         X ≥ 0 ⇒ X^k/k! ≥ 0
    close_self    0 ≤ t ⇒ |t − 0| ≤ t
    pw_hv_le      (1/2)^j ≤ 1
    tail_small    the statement above
-/
import ym.ExpRat
import lib.RatArch

namespace ExpSmall

open DetChain LibRing LibCS LibGron LibCauchy LibRat LibIVTRoot LibExpCauchy LibGeomCauchy

theorem le_of_nn (a b c : Q) (h : ratPos.nn c) (e : c = sub ratR b a) : le ratR ratPos a b := by
  show ratPos.nn (sub ratR b a)
  rw [← e]; exact h

theorem et_nn (X : Q) (hX : ratPos.nn X) : ∀ k, ratPos.nn (et ratR ratPos ratOF X k)
  | 0 => LibOF.nn_one ratR ratPos
  | k + 1 => ratPos.nn_mul _ _ (ratPos.nn_mul _ _ (et_nn X hX k) hX)
      (LibOF.nn_inv ratR ratPos ratOF _ (cast_succ_pos ratR ratPos ratOF ExpRat.one_ne k).1
        (cast_succ_pos ratR ratPos ratOF ExpRat.one_ne k).2)

theorem close_self (t : Q) (ht : ratPos.nn t) : Close ratR ratPos t t ratR.zero := by
  constructor
  · exact le_of_nn _ _ ratR.zero (ratPos.nn_zero) (by unfold sub; lib_ring)
  · exact le_of_nn _ _ (ratR.add t t) (ratPos.nn_add _ _ ht ht) (by unfold sub; lib_ring)

theorem pw_hv_le (j : Nat) : le ratR ratPos (LibGeomCauchy.pw ratR (hv ratR ratPos ratOF) j) ratR.one := by
  have h2 := pw_two ratR (hv_two ratR ratPos ratOF ExpRat.one_ne) j
  have h1 := one_le_pw2 ratR ratPos j
  have hn := pw_nn ratR ratPos (hv_nn ratR ratPos ratOF ExpRat.one_ne) j
  -- 1 − (1/2)^j = (1/2)^j (2^j − 1)
  refine le_of_nn _ _ _ (ratPos.nn_mul _ _ hn h1) ?_
  unfold sub
  generalize LibGeomCauchy.pw ratR (hv ratR ratPos ratOF) j = a at *
  generalize LibGeomCauchy.pw ratR (two ratR) j = b at *
  lib_lc ratR [h2] [ratR.one]

/-- the upper half of `Close`: |y − 0| ≤ e gives y ≤ e -/
theorem le_of_close (e y : Q) (h : Close ratR ratPos e y ratR.zero) : le ratR ratPos y e := by
  have t := h.1
  show ratPos.nn (sub ratR e y)
  have q : sub ratR e (sub ratR y ratR.zero) = sub ratR e y := by unfold sub; lib_ring
  have t' : ratPos.nn (sub ratR e (sub ratR y ratR.zero)) := t
  rw [q] at t'
  exact t'

/-- **the exponential terms are eventually below any δ > 0** -/
theorem tail_small (X δ : Q) (hX : ratPos.nn X) (hδ : ratPos.nn δ) (hδ0 : δ ≠ ratR.zero) :
    ∃ N0, ∀ j, ratPos.nn (et ratR ratPos ratOF X (N0 + j)) ∧ le ratR ratPos (et ratR ratPos ratOF X (N0 + j)) δ := by
  obtain ⟨K0, hK0⟩ := LibRatArch.rat_arch (ratR.mul (two ratR) X)
  have hx : Close ratR ratPos X X ratR.zero := close_self X hX
  have hT := et_nn X hX K0
  have s1 := et_tail ratR ratPos ratOF ExpRat.one_ne hX hx K0 hK0 hT (close_self _ hT)
  obtain ⟨n, hn⟩ := LibRatArch.rat_arch (ratR.mul (et ratR ratPos ratOF X K0) (ratOF.inv δ))
  -- T (1/2)^n ≤ δ
  have hn2 := le_trans ratR ratPos hn (cast_le_pw2 ratR ratPos n)
  have hi := ratOF.mul_inv δ hδ0
  have h2 := pw_two ratR (hv_two ratR ratPos ratOF ExpRat.one_ne) n
  have hh := pw_nn ratR ratPos (hv_nn ratR ratPos ratOF ExpRat.one_ne) n
  have b1 : le ratR ratPos (ratR.mul (et ratR ratPos ratOF X K0) (LibGeomCauchy.pw ratR (hv ratR ratPos ratOF) n)) δ := by
    refine le_of_nn _ _ _ (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hn2 hδ) hh) ?_
    unfold sub
    generalize ratOF.inv δ = d at *
    generalize LibGeomCauchy.pw ratR (hv ratR ratPos ratOF) n = a at *
    generalize LibGeomCauchy.pw ratR (two ratR) n = b at *
    generalize et ratR ratPos ratOF X K0 = T at *
    lib_lc ratR [hi, h2] [ratR.neg (ratR.mul T a), δ]
  have e0 := le_trans ratR ratPos (le_of_close _ _ (s1 n)) b1
  have hT0 := et_nn X hX (K0 + n)
  have c0 : Close ratR ratPos δ (et ratR ratPos ratOF X (K0 + n)) ratR.zero := by
    constructor
    · have q : sub ratR δ (sub ratR (et ratR ratPos ratOF X (K0 + n)) ratR.zero)
          = sub ratR δ (et ratR ratPos ratOF X (K0 + n)) := by unfold sub; lib_ring
      show ratPos.nn _
      rw [q]; exact e0
    · exact le_of_nn _ _ (ratR.add δ (et ratR ratPos ratOF X (K0 + n))) (ratPos.nn_add _ _ hδ hT0)
        (by unfold sub; lib_ring)
  have hK1 : le ratR ratPos (ratR.mul (two ratR) X) (castN ratR (K0 + n)) :=
    le_trans ratR ratPos hK0 (cast_mono ratR ratPos K0 n)
  have s2 := et_tail ratR ratPos ratOF ExpRat.one_ne hX hx (K0 + n) hK1 hδ c0
  refine ⟨K0 + n, fun j => ⟨et_nn X hX _, ?_⟩⟩
  refine le_trans ratR ratPos (le_of_close _ _ (s2 j)) ?_
  have p := pw_hv_le j
  refine le_of_nn _ _ (ratR.mul δ (sub ratR ratR.one (LibGeomCauchy.pw ratR (hv ratR ratPos ratOF) j))) (ratPos.nn_mul _ _ hδ p) ?_
  unfold sub; lib_ring

end ExpSmall

#print axioms ExpSmall.le_of_nn
#print axioms ExpSmall.et_nn
#print axioms ExpSmall.close_self
#print axioms ExpSmall.pw_hv_le
#print axioms ExpSmall.le_of_close
#print axioms ExpSmall.tail_small
