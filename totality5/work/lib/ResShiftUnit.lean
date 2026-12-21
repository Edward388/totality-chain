/-
  lib/ResShiftUnit.lean — T46 shared library: translation invariance of the resultant when the leading
  coefficient of f is a unit (any commutative ring), and integer instances of the scaling law.
    ceq_trans, unit_monic   f ≡ a · (u f) with u f monic when a u = 1
    res_shift_unit          Res_n(f(x + t), g(x + t)) = Res_n(f, g)
    demo_scale_val, demo_scale   Res(4x^2 + 1, 2x + 2) = 20 = 2^2 · Res(x^2 + 1, x + 2) (scaling x ↦ 2x)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ResScaleUnit

namespace LibResShiftUnit
open DetChain LibRing LibDet LibPoly LibSylvRes LibSylvScal LibTaylorShift LibResCoprime LibTaylorLin LibDerTaylor
  LibResScaleX LibResScaleUnit

variable {R : Type} (K : CRing R)

theorem ceq_trans (p q r : List R) (h1 : CEq K p q) (h2 : CEq K q r) : CEq K p r := fun c => (h1 c).trans (h2 c)

theorem unit_monic (f : List R) (a u : R) (hu : K.mul a u = K.one) : CEq K f (mulC K a (mulC K u f)) := fun c => by
  rw [cf_mulC, cf_mulC]
  calc cf K f c = K.mul (K.mul a u) (cf K f c) := by rw [hu]; lib_ring
    _ = _ := by lib_ring

/-- **Res_n(f(x + t), g(x + t)) = Res_n(f, g)** for f of degree m' + 1 with unit leading coefficient a. -/
theorem res_shift_unit (n m' : Nat) (f g : List R) (hf : f.length = m' + 2) (a u : R) (hm : cf K f (m' + 1) = a)
    (hu : K.mul a u = K.one) (hg : g.length ≤ n + 1) (t : R) :
    det K (n + (m' + 1)) (sylv K n (taylor K t f) (taylor K t g)) = det K (n + (m' + 1)) (sylv K n f g) := by
  have hF : (mulC K u f).length = m' + 2 := (LibEulerFF.len_map _ _).trans hf
  have hM : cf K (mulC K u f) (m' + 1) = K.one := by
    rw [cf_mulC, hm]; rw [← hu]; lib_ring
  have c1 : CEq K (taylor K t f) (mulC K a (taylor K t (mulC K u f))) :=
    ceq_trans K _ _ _ (taylor_ceq K t _ _ (unit_monic K f a u hu)) (taylor_mulC K t a _)
  rw [det_ext K _ _ _ (fun i k _ _ => sylv_ceq_f K n _ _ _ c1 i k), res_scal_f,
    LibResShiftGen.res_shift_gen K n m' _ g hF hM hg t]
  exact ((det_ext K _ (sylv K n f g) _ (fun i k _ _ => sylv_ceq_f K n _ _ _ (unit_monic K f a u hu) i k)).trans
    (res_scal_f K (m' + 1) n _ g a)).symm

theorem demo_scale_val : det LibInt.intR 3 (sylv LibInt.intR 1 [1, 0, 4] [2, 2]) = 20 := by rfl

theorem demo_scale : det LibInt.intR (1 + 2) (sylv LibInt.intR 1 (scaleX LibInt.intR 2 [1, 0, 1]) (scaleX LibInt.intR 2 [2, 1]))
    = LibInt.intR.mul (pw LibInt.intR 2 (1 * 2)) (det LibInt.intR (1 + 2) (sylv LibInt.intR 1 [1, 0, 1] [2, 1])) := by rfl

end LibResShiftUnit

#print axioms LibResShiftUnit.ceq_trans
#print axioms LibResShiftUnit.unit_monic
#print axioms LibResShiftUnit.res_shift_unit
#print axioms LibResShiftUnit.demo_scale_val
#print axioms LibResShiftUnit.demo_scale
