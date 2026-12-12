/-
  lib/GeomSumLim.lean — T46 shared library: the geometric series with ratio 1/2 (Archimedean ordered field, 1 ≠ 0).
    geom_sum_half           Σ_{k<n} (1/2)^k = 2 − 2 (1/2)^n
    sconv_congr             termwise equal sequences have the same limits (no funext)
    geom_sum_lim            Σ_{k<n} (1/2)^k → 2
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SConvGeom
import lib.SConvField
import lib.SConvPoly

namespace LibGeomSumLim
open DetChain LibRing LibCS LibGron LibCauchy LibMetricTop LibSeqCont LibIVTRoot LibSConvPoly LibSConvGeom

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

include h10 in
theorem geom_sum_half : ∀ n,
    fsum K (LibGeomCauchy.pw K (hv K P F)) n = sub K (two K) (K.mul (two K) (LibGeomCauchy.pw K (hv K P F) n))
  | 0 => by
    show K.zero = sub K (two K) (K.mul (two K) K.one)
    unfold sub; lib_ring
  | n + 1 => by
    show K.add (fsum K (LibGeomCauchy.pw K (hv K P F)) n) (LibGeomCauchy.pw K (hv K P F) n)
      = sub K (two K) (K.mul (two K) (K.mul (LibGeomCauchy.pw K (hv K P F) n) (hv K P F)))
    rw [geom_sum_half n]
    have t := hv_two K P F h10
    unfold two at t ⊢
    unfold sub
    lib_lc K [t] [LibGeomCauchy.pw K (hv K P F) n]

theorem sconv_congr {x y : Nat → R} {L : R} (h : ∀ n, x n = y n) (hx : SConv K P (kSp K P) x L) :
    SConv K P (kSp K P) y L := fun e he => by
  obtain ⟨N, hN⟩ := hx e he
  exact ⟨N, fun n hn => by have t := hN n hn; rw [h n] at t; exact t⟩

include h10 in
/-- **Σ (1/2)^k → 2.** -/
theorem geom_sum_lim (arch : ∀ x, ∃ n, le K P x (castN K n)) :
    SConv K P (kSp K P) (fsum K (LibGeomCauchy.pw K (hv K P F))) (two K) := by
  have g := sconv_geom K P F h10 arch (two K) (LibGeomCauchy.nn_two K P)
  have s := LibSConvField.sconv_sub K P F (sconv_const K P (kSp K P) (two K)) g
  have s' : SConv K P (kSp K P) (fun n => sub K (two K) (K.mul (two K) (LibGeomCauchy.pw K (hv K P F) n))) (two K) :=
    fun e he => by
      obtain ⟨N, hN⟩ := s e he
      exact ⟨N, fun n hn => by
        have t := hN n hn
        rw [show sub K (two K) K.zero = two K by unfold sub; lib_ring] at t
        exact t⟩
  exact sconv_congr K P (fun n => (geom_sum_half K P F h10 n).symm) s'

end LibGeomSumLim

#print axioms LibGeomSumLim.geom_sum_half
#print axioms LibGeomSumLim.sconv_congr
#print axioms LibGeomSumLim.geom_sum_lim
