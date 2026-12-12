/-
  lib/CsSnHalf.lean — T46 shared library: concrete lower bounds for the cosine and sine limits at 1/2
  (ordered field, 1 ≠ 0; h = 1/2).
    half_close              |1/2| ≤ 1/2,  1/2 ≤ 1
    cs_half_lower           cs (1/2) n → C ⇒ 5/8 − e ≤ C   (5/8 = 1 − 3/8)
    sn_half_lower           sn (1/2) n → S ⇒ 1/8 − e ≤ S   (1/8 = h³)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CsSnLimLower
import lib.CsSnCauchy

namespace LibCsSnHalf
open DetChain LibRing LibCS LibGron LibCauchy LibIVTRoot LibMetricTop LibSeqCont LibSinCosSeries LibCsSnLimLower
  LibCsSnCauchy

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

include h10 in
theorem half_close : Close K P (hv K P F) (hv K P F) K.zero ∧ le K P (hv K P F) K.one := by
  have e := hv_two K P F h10
  have hn := hv_nn K P F h10
  have r : le K P (hv K P F) (hv K P F) := by
    show P.nn (sub K (hv K P F) (hv K P F))
    rw [show sub K (hv K P F) (hv K P F) = K.zero by unfold sub; lib_ring]
    exact P.nn_zero
  refine ⟨nn_close K P hn r, ?_⟩
  show P.nn (sub K K.one (hv K P F))
  rw [show sub K K.one (hv K P F) = hv K P F by unfold two at e; unfold sub; lib_lc K [e] [K.neg K.one]]
  exact hn

include h10 in
/-- **cos (1/2) ≥ 5/8** (up to e). -/
theorem cs_half_lower {C : R} (hC : SConv K P (kSp K P) (cs K P F (hv K P F)) C) :
    ∀ e, PosE K P e →
      le K P (sub K (sub K K.one (K.mul (K.add K.one (two K)) (K.mul (hv K P F) (K.mul (hv K P F) (hv K P F))))) e) C := by
  intro e he
  have t := cs_lim_lower K P F h10 (half_close K P F h10).1 (half_close K P F h10).2 hC e he
  rw [show sub K K.one (K.add (K.mul (K.mul (K.mul (hv K P F) (hv K P F)) (K.mul K.one (hv K P F))) (K.add K.one (two K))) e)
    = sub K (sub K K.one (K.mul (K.add K.one (two K)) (K.mul (hv K P F) (K.mul (hv K P F) (hv K P F))))) e by
    unfold sub; lib_ring] at t
  exact t

include h10 in
/-- **sin (1/2) ≥ 1/8** (up to e). -/
theorem sn_half_lower {S : R} (hS : SConv K P (kSp K P) (sn K P F (hv K P F)) S) :
    ∀ e, PosE K P e → le K P (sub K (K.mul (hv K P F) (K.mul (hv K P F) (hv K P F))) e) S := by
  intro e he
  have t := sn_lim_lower K P F h10 (half_close K P F h10).1 (half_close K P F h10).2 hS e he
  have q := hv_two K P F h10
  rw [show sub K (hv K P F) (K.add (K.mul (K.mul (K.mul (hv K P F) (hv K P F)) (K.mul K.one (hv K P F))) (K.add K.one (two K))) e)
    = sub K (K.mul (hv K P F) (K.mul (hv K P F) (hv K P F))) e by
    unfold two at q ⊢; unfold sub
    lib_lc K [q] [K.neg (K.mul (hv K P F) (K.add (K.mul (K.add K.one K.one) (hv K P F)) K.one))]] at t
  exact t

end LibCsSnHalf

#print axioms LibCsSnHalf.half_close
#print axioms LibCsSnHalf.cs_half_lower
#print axioms LibCsSnHalf.sn_half_lower
