/-
  lib/SConvGeom.lean — T46 shared library: geometric sequences with ratio 1/2 tend to 0
  (Archimedean ordered field, 1 ≠ 0; SConv in kSp).
    sconv_geom              D ≥ 0 ⇒ D (1/2)^n → 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.IVTRoot
import lib.SeqCont

namespace LibSConvGeom
open DetChain LibRing LibCS LibGron LibCauchy LibMetricTop LibSeqCont LibIVTRoot

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

include h10 in
/-- **D (1/2)^n → 0.** -/
theorem sconv_geom (arch : ∀ x, ∃ n, le K P x (castN K n)) (D : R) (hD : P.nn D) :
    SConv K P (kSp K P) (fun n => K.mul D (LibGeomCauchy.pw K (hv K P F) n)) K.zero := fun e he => by
  obtain ⟨N, hN⟩ := pw_small K P F h10 arch D hD he
  refine ⟨N, fun n hn => ?_⟩
  have hx : P.nn (K.mul D (LibGeomCauchy.pw K (hv K P F) n)) :=
    P.nn_mul _ _ hD (LibGeomCauchy.pw_nn K P (hv_nn K P F h10) n)
  have a := hN n hn
  constructor
  · show P.nn (sub K e (sub K (K.mul D (LibGeomCauchy.pw K (hv K P F) n)) K.zero))
    have q : sub K e (sub K (K.mul D (LibGeomCauchy.pw K (hv K P F) n)) K.zero)
        = sub K e (K.mul D (LibGeomCauchy.pw K (hv K P F) n)) := by unfold sub; lib_ring
    rw [q]; exact a
  · show P.nn (sub K e (sub K K.zero (K.mul D (LibGeomCauchy.pw K (hv K P F) n))))
    have q : sub K e (sub K K.zero (K.mul D (LibGeomCauchy.pw K (hv K P F) n)))
        = K.add e (K.mul D (LibGeomCauchy.pw K (hv K P F) n)) := by unfold sub; lib_ring
    rw [q]; exact P.nn_add _ _ he.1 hx

end LibSConvGeom

#print axioms LibSConvGeom.sconv_geom
