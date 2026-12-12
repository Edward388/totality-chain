/-
  lib/SConvDom.lean — T46 shared library: domination by a null sequence (ordered field, SConv in kSp).
    sconv_dom               |x_n| ≤ y_n and y_n → 0 ⇒ x_n → 0
    sconv_dom_lim           |x_n − L| ≤ y_n and y_n → 0 ⇒ x_n → L
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SeqCont

namespace LibSConvDom
open DetChain LibRing LibCS LibGron LibCauchy LibMetricTop LibSeqCont

variable {R : Type} (K : CRing R) (P : Pos K)

theorem sconv_dom_lim {x y : Nat → R} {L : R} (hd : ∀ n, Close K P (y n) (x n) L)
    (hy : SConv K P (kSp K P) y K.zero) : SConv K P (kSp K P) x L := fun e he => by
  obtain ⟨N, hN⟩ := hy e he
  refine ⟨N, fun n hn => ?_⟩
  have b : le K P (y n) e := by
    have t := (hN n hn).1
    show P.nn (sub K e (y n))
    rw [show sub K e (y n) = sub K e (sub K (y n) K.zero) by unfold sub; lib_ring]
    exact t
  exact close_mono K P b (hd n)

/-- **Domination by a null sequence.** -/
theorem sconv_dom {x y : Nat → R} (hd : ∀ n, Close K P (y n) (x n) K.zero)
    (hy : SConv K P (kSp K P) y K.zero) : SConv K P (kSp K P) x K.zero :=
  sconv_dom_lim K P hd hy

end LibSConvDom

#print axioms LibSConvDom.sconv_dom_lim
#print axioms LibSConvDom.sconv_dom
