/-
  ns/CNEnergyQ.lean — T37 goal G795cnB-E (the concrete energy identity of one Crank-Nicolson mode): for complex
  3-vectors a, a', a nonlinear value Nv and r = a' - (a + h (Nv - kappa m)) with m = (a + a')/2 (the residual
  cnRes of stmt/NSCNR at one mode, kappa = nu |k|^2):
      |a'|^2 = |a|^2 + 2h <m, Nv> - 2h kappa |m|^2 + 2 <m, r>
  (<., .> the real inner product ns/FlatV.vdot). Summed over the box with ns/NonlinOrth this gives the energy step.
    mode_id    the statement
    young_mode 2c <u, r> <= c^2 |u|^2 + |r|^2
    ex2, vn_nn, dot_sc, uu_eq, par_mode   helpers
    step_mode  one mode of the energy step (the nonlinear term kept)
  Lean 4 core plus ns/CNZero, ns/FlatV, hodge/PpLip. Proofs by hand.
-/
import ns.CNZero
import ns.FlatV
import hodge.PpLip

namespace CNEnergyQ
open LibRat LibRing GalerkinQ GalerkinCN FlatV

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **The energy identity of one mode.** -/
theorem mode_id (a a' Nv : V) (h κ : Q) :
    vnorm2 a' = A (A (A (vnorm2 a) (M (M (qI 2) h) (vdot (vsc halfQ (vadd a a')) Nv)))
      (N (M (M (M (qI 2) h) κ) (vnorm2 (vsc halfQ (vadd a a'))))))
      (M (qI 2) (vdot (vsc halfQ (vadd a a'))
        (vadd a' (vneg (vadd a (vsc h (vadd Nv (vneg (vsc κ (vsc halfQ (vadd a a'))))))))))) := by
  have key : A (A (A (vnorm2 a) (M (M (qI 2) h) (vdot (vsc halfQ (vadd a a')) Nv)))
      (N (M (M (M (qI 2) h) κ) (vnorm2 (vsc halfQ (vadd a a'))))))
      (M (qI 2) (vdot (vsc halfQ (vadd a a'))
        (vadd a' (vneg (vadd a (vsc h (vadd Nv (vneg (vsc κ (vsc halfQ (vadd a a')))))))))))
      = A (vnorm2 a) (M (A (vnorm2 a') (N (vnorm2 a))) (M (qI 2) halfQ)) := by
    show (A (A (A (A (A (A (M a.x.re a.x.re) (M a.x.im a.x.im)) (A (M a.y.re a.y.re) (M a.y.im a.y.im))) (A (M a.z.re a.z.re) (M a.z.im a.z.im))) (M (M (qI 2) h) (A (A (A (A (A (M (M halfQ (A a.x.re a'.x.re)) Nv.x.re) (M (M halfQ (A a.x.im a'.x.im)) Nv.x.im)) (M (M halfQ (A a.y.re a'.y.re)) Nv.y.re)) (M (M halfQ (A a.y.im a'.y.im)) Nv.y.im)) (M (M halfQ (A a.z.re a'.z.re)) Nv.z.re)) (M (M halfQ (A a.z.im a'.z.im)) Nv.z.im)))) (N (M (M (M (qI 2) h) κ) (A (A (A (M (M halfQ (A a.x.re a'.x.re)) (M halfQ (A a.x.re a'.x.re))) (M (M halfQ (A a.x.im a'.x.im)) (M halfQ (A a.x.im a'.x.im)))) (A (M (M halfQ (A a.y.re a'.y.re)) (M halfQ (A a.y.re a'.y.re))) (M (M halfQ (A a.y.im a'.y.im)) (M halfQ (A a.y.im a'.y.im))))) (A (M (M halfQ (A a.z.re a'.z.re)) (M halfQ (A a.z.re a'.z.re))) (M (M halfQ (A a.z.im a'.z.im)) (M halfQ (A a.z.im a'.z.im)))))))) (M (qI 2) (A (A (A (A (A (M (M halfQ (A a.x.re a'.x.re)) (A a'.x.re (M (N ratR.one) (A a.x.re (M h (A Nv.x.re (M (N ratR.one) (M κ (M halfQ (A a.x.re a'.x.re)))))))))) (M (M halfQ (A a.x.im a'.x.im)) (A a'.x.im (M (N ratR.one) (A a.x.im (M h (A Nv.x.im (M (N ratR.one) (M κ (M halfQ (A a.x.im a'.x.im))))))))))) (M (M halfQ (A a.y.re a'.y.re)) (A a'.y.re (M (N ratR.one) (A a.y.re (M h (A Nv.y.re (M (N ratR.one) (M κ (M halfQ (A a.y.re a'.y.re))))))))))) (M (M halfQ (A a.y.im a'.y.im)) (A a'.y.im (M (N ratR.one) (A a.y.im (M h (A Nv.y.im (M (N ratR.one) (M κ (M halfQ (A a.y.im a'.y.im))))))))))) (M (M halfQ (A a.z.re a'.z.re)) (A a'.z.re (M (N ratR.one) (A a.z.re (M h (A Nv.z.re (M (N ratR.one) (M κ (M halfQ (A a.z.re a'.z.re))))))))))) (M (M halfQ (A a.z.im a'.z.im)) (A a'.z.im (M (N ratR.one) (A a.z.im (M h (A Nv.z.im (M (N ratR.one) (M κ (M halfQ (A a.z.im a'.z.im))))))))))))) = (A (A (A (A (M a.x.re a.x.re) (M a.x.im a.x.im)) (A (M a.y.re a.y.re) (M a.y.im a.y.im))) (A (M a.z.re a.z.re) (M a.z.im a.z.im))) (M (A (A (A (A (M a'.x.re a'.x.re) (M a'.x.im a'.x.im)) (A (M a'.y.re a'.y.re) (M a'.y.im a'.y.im))) (A (M a'.z.re a'.z.re) (M a'.z.im a'.z.im))) (N (A (A (A (M a.x.re a.x.re) (M a.x.im a.x.im)) (A (M a.y.re a.y.re) (M a.y.im a.y.im))) (A (M a.z.re a.z.re) (M a.z.im a.z.im))))) (M (qI 2) halfQ)))
    lib_ring
  rw [key, CNZero.two_half]
  lib_ring

/-- **Young's inequality for one mode:** 2c <u, r> <= c^2 |u|^2 + |r|^2. -/
theorem young_mode (u r : V) (c : Q) :
    ratPos.nn (A (A (M (M c c) (vnorm2 u)) (vnorm2 r)) (N (M (M (qI 2) c) (vdot u r)))) := by
  rw [CNZero.two_eq]
  show ratPos.nn (A (A (M (M c c) (A (A (A (M u.x.re u.x.re) (M u.x.im u.x.im)) (A (M u.y.re u.y.re) (M u.y.im u.y.im))) (A (M u.z.re u.z.re) (M u.z.im u.z.im)))) (A (A (A (M r.x.re r.x.re) (M r.x.im r.x.im)) (A (M r.y.re r.y.re) (M r.y.im r.y.im))) (A (M r.z.re r.z.re) (M r.z.im r.z.im)))) (N (M (M (A ratR.one ratR.one) c) (A (A (A (A (A (M u.x.re r.x.re) (M u.x.im r.x.im)) (M u.y.re r.y.re)) (M u.y.im r.y.im)) (M u.z.re r.z.re)) (M u.z.im r.z.im)))))
  exact PpLip.nn_eq (by lib_ring) (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_sq (A (M c u.x.re) (N r.x.re))) (ratPos.nn_sq (A (M c u.x.im) (N r.x.im)))) (ratPos.nn_sq (A (M c u.y.re) (N r.y.re)))) (ratPos.nn_sq (A (M c u.y.im) (N r.y.im)))) (ratPos.nn_sq (A (M c u.z.re) (N r.z.re)))) (ratPos.nn_sq (A (M c u.z.im) (N r.z.im))))

theorem ex2 : ratPos.nn (qI 2) := ⟨2, rfl⟩

theorem vn_nn (v : V) : ratPos.nn (vnorm2 v) := by
  show ratPos.nn (A (A (A (M v.x.re v.x.re) (M v.x.im v.x.im)) (A (M v.y.re v.y.re) (M v.y.im v.y.im))) (A (M v.z.re v.z.re) (M v.z.im v.z.im)))
  exact ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _))
    (ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _))) (ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _))

theorem dot_sc (q : Q) (m r : V) : vdot (vsc q m) r = M q (vdot m r) := by
  show (A (A (A (A (A (M (M q m.x.re) r.x.re) (M (M q m.x.im) r.x.im)) (M (M q m.y.re) r.y.re)) (M (M q m.y.im) r.y.im)) (M (M q m.z.re) r.z.re)) (M (M q m.z.im) r.z.im)) = M q (A (A (A (A (A (M m.x.re r.x.re) (M m.x.im r.x.im)) (M m.y.re r.y.re)) (M m.y.im r.y.im)) (M m.z.re r.z.re)) (M m.z.im r.z.im))
  lib_ring

theorem uu_eq (a a' : V) : vnorm2 (vsc (qI 2) (vsc halfQ (vadd a a'))) = vnorm2 (vadd a a') := by
  have e : (A (A (A (M (M (qI 2) (M halfQ (A a.x.re a'.x.re))) (M (qI 2) (M halfQ (A a.x.re a'.x.re)))) (M (M (qI 2) (M halfQ (A a.x.im a'.x.im))) (M (qI 2) (M halfQ (A a.x.im a'.x.im))))) (A (M (M (qI 2) (M halfQ (A a.y.re a'.y.re))) (M (qI 2) (M halfQ (A a.y.re a'.y.re)))) (M (M (qI 2) (M halfQ (A a.y.im a'.y.im))) (M (qI 2) (M halfQ (A a.y.im a'.y.im)))))) (A (M (M (qI 2) (M halfQ (A a.z.re a'.z.re))) (M (qI 2) (M halfQ (A a.z.re a'.z.re)))) (M (M (qI 2) (M halfQ (A a.z.im a'.z.im))) (M (qI 2) (M halfQ (A a.z.im a'.z.im)))))) = M (M (M (qI 2) halfQ) (M (qI 2) halfQ)) (A (A (A (M (A a.x.re a'.x.re) (A a.x.re a'.x.re)) (M (A a.x.im a'.x.im) (A a.x.im a'.x.im))) (A (M (A a.y.re a'.y.re) (A a.y.re a'.y.re)) (M (A a.y.im a'.y.im) (A a.y.im a'.y.im)))) (A (M (A a.z.re a'.z.re) (A a.z.re a'.z.re)) (M (A a.z.im a'.z.im) (A a.z.im a'.z.im)))) := by lib_ring
  show (A (A (A (M (M (qI 2) (M halfQ (A a.x.re a'.x.re))) (M (qI 2) (M halfQ (A a.x.re a'.x.re)))) (M (M (qI 2) (M halfQ (A a.x.im a'.x.im))) (M (qI 2) (M halfQ (A a.x.im a'.x.im))))) (A (M (M (qI 2) (M halfQ (A a.y.re a'.y.re))) (M (qI 2) (M halfQ (A a.y.re a'.y.re)))) (M (M (qI 2) (M halfQ (A a.y.im a'.y.im))) (M (qI 2) (M halfQ (A a.y.im a'.y.im)))))) (A (M (M (qI 2) (M halfQ (A a.z.re a'.z.re))) (M (qI 2) (M halfQ (A a.z.re a'.z.re)))) (M (M (qI 2) (M halfQ (A a.z.im a'.z.im))) (M (qI 2) (M halfQ (A a.z.im a'.z.im)))))) = (A (A (A (M (A a.x.re a'.x.re) (A a.x.re a'.x.re)) (M (A a.x.im a'.x.im) (A a.x.im a'.x.im))) (A (M (A a.y.re a'.y.re) (A a.y.re a'.y.re)) (M (A a.y.im a'.y.im) (A a.y.im a'.y.im)))) (A (M (A a.z.re a'.z.re) (A a.z.re a'.z.re)) (M (A a.z.im a'.z.im) (A a.z.im a'.z.im))))
  rw [e, CNZero.two_half]
  lib_ring

theorem par_mode (a a' : V) :
    ratPos.nn (A (A (A (vnorm2 a) (vnorm2 a)) (A (vnorm2 a') (vnorm2 a'))) (N (vnorm2 (vadd a a')))) := by
  have e : A (A (A (vnorm2 a) (vnorm2 a)) (A (vnorm2 a') (vnorm2 a'))) (N (vnorm2 (vadd a a')))
      = vnorm2 (vadd a (vneg a')) := by
    show A (A (A (A (A (A (M a.x.re a.x.re) (M a.x.im a.x.im)) (A (M a.y.re a.y.re) (M a.y.im a.y.im))) (A (M a.z.re a.z.re) (M a.z.im a.z.im))) (A (A (A (M a.x.re a.x.re) (M a.x.im a.x.im)) (A (M a.y.re a.y.re) (M a.y.im a.y.im))) (A (M a.z.re a.z.re) (M a.z.im a.z.im)))) (A (A (A (A (M a'.x.re a'.x.re) (M a'.x.im a'.x.im)) (A (M a'.y.re a'.y.re) (M a'.y.im a'.y.im))) (A (M a'.z.re a'.z.re) (M a'.z.im a'.z.im))) (A (A (A (M a'.x.re a'.x.re) (M a'.x.im a'.x.im)) (A (M a'.y.re a'.y.re) (M a'.y.im a'.y.im))) (A (M a'.z.re a'.z.re) (M a'.z.im a'.z.im))))) (N (A (A (A (M (A a.x.re a'.x.re) (A a.x.re a'.x.re)) (M (A a.x.im a'.x.im) (A a.x.im a'.x.im))) (A (M (A a.y.re a'.y.re) (A a.y.re a'.y.re)) (M (A a.y.im a'.y.im) (A a.y.im a'.y.im)))) (A (M (A a.z.re a'.z.re) (A a.z.re a'.z.re)) (M (A a.z.im a'.z.im) (A a.z.im a'.z.im)))))
      = (A (A (A (M (A a.x.re (M (N ratR.one) a'.x.re)) (A a.x.re (M (N ratR.one) a'.x.re))) (M (A a.x.im (M (N ratR.one) a'.x.im)) (A a.x.im (M (N ratR.one) a'.x.im)))) (A (M (A a.y.re (M (N ratR.one) a'.y.re)) (A a.y.re (M (N ratR.one) a'.y.re))) (M (A a.y.im (M (N ratR.one) a'.y.im)) (A a.y.im (M (N ratR.one) a'.y.im))))) (A (M (A a.z.re (M (N ratR.one) a'.z.re)) (A a.z.re (M (N ratR.one) a'.z.re))) (M (A a.z.im (M (N ratR.one) a'.z.im)) (A a.z.im (M (N ratR.one) a'.z.im)))))
    lib_ring
  rw [e]
  exact vn_nn _

/-- **One mode of the energy step**: with c, h, kappa >= 0,
  2c|a|^2 + c^2(2|a'|^2 + 2|a|^2) + |r|^2 - 2c|a'|^2 + 4ch <m, Nv> >= 0. -/
theorem step_mode (a a' Nv : V) (h κ c : Q) (hc : ratPos.nn c) (hh : ratPos.nn h) (hκ : ratPos.nn κ) :
    ratPos.nn (A (A (A (A (M (M (qI 2) c) (vnorm2 a)) (M (M c c) (A (A (vnorm2 a') (vnorm2 a')) (A (vnorm2 a) (vnorm2 a))))) (vnorm2 (vadd a' (vneg (vadd a (vsc h (vadd Nv (vneg (vsc κ (vsc halfQ (vadd a a'))))))))))) (N (M (M (qI 2) c) (vnorm2 a')))) (M (M (M (M (qI 2) (qI 2)) c) h) (vdot (vsc halfQ (vadd a a')) Nv))) := by
  have eq1 := mode_id a a' Nv h κ
  have z1 : A (A (A (A (vnorm2 a) (M (M (qI 2) h) (vdot (vsc halfQ (vadd a a')) Nv))) (N (M (M (M (qI 2) h) κ) (vnorm2 (vsc halfQ (vadd a a')))))) (M (qI 2) (vdot (vsc halfQ (vadd a a')) (vadd a' (vneg (vadd a (vsc h (vadd Nv (vneg (vsc κ (vsc halfQ (vadd a a')))))))))))) (N (vnorm2 a')) = ratR.zero := by
    rw [← eq1]
    lib_ring
  have z2 : A (vdot (vsc (qI 2) (vsc halfQ (vadd a a'))) (vadd a' (vneg (vadd a (vsc h (vadd Nv (vneg (vsc κ (vsc halfQ (vadd a a')))))))))) (N (M (qI 2) (vdot (vsc halfQ (vadd a a')) (vadd a' (vneg (vadd a (vsc h (vadd Nv (vneg (vsc κ (vsc halfQ (vadd a a')))))))))))) = ratR.zero := by
    rw [dot_sc]
    lib_ring
  have eu : (vnorm2 (vsc (qI 2) (vsc halfQ (vadd a a')))) = (vnorm2 (vadd a a')) := by
    exact uu_eq a a'
  have y := young_mode (vsc (qI 2) (vsc halfQ (vadd a a'))) (vadd a' (vneg (vadd a (vsc h (vadd Nv (vneg (vsc κ (vsc halfQ (vadd a a'))))))))) c
  have par := par_mode a a'
  have nm : ratPos.nn (vnorm2 (vsc halfQ (vadd a a'))) := vn_nn (vsc halfQ (vadd a a'))
  have e : (A (A (A (A (M (M (qI 2) c) (vnorm2 a)) (M (M c c) (A (A (vnorm2 a') (vnorm2 a')) (A (vnorm2 a) (vnorm2 a))))) (vnorm2 (vadd a' (vneg (vadd a (vsc h (vadd Nv (vneg (vsc κ (vsc halfQ (vadd a a'))))))))))) (N (M (M (qI 2) c) (vnorm2 a')))) (M (M (M (M (qI 2) (qI 2)) c) h) (vdot (vsc halfQ (vadd a a')) Nv))) = (A (A (A (A (A (A (M (M c c) (vnorm2 (vsc (qI 2) (vsc halfQ (vadd a a'))))) (vnorm2 (vadd a' (vneg (vadd a (vsc h (vadd Nv (vneg (vsc κ (vsc halfQ (vadd a a'))))))))))) (N (M (M (qI 2) c) (vdot (vsc (qI 2) (vsc halfQ (vadd a a'))) (vadd a' (vneg (vadd a (vsc h (vadd Nv (vneg (vsc κ (vsc halfQ (vadd a a'))))))))))))) (M (M c c) (A (A (A (vnorm2 a) (vnorm2 a)) (A (vnorm2 a') (vnorm2 a'))) (N (vnorm2 (vsc (qI 2) (vsc halfQ (vadd a a')))))))) (M (M (M (M (qI 2) (qI 2)) c) h) (M κ (vnorm2 (vsc halfQ (vadd a a')))))) (M (M (qI 2) c) (A (A (A (A (vnorm2 a) (M (M (qI 2) h) (vdot (vsc halfQ (vadd a a')) Nv))) (N (M (M (M (qI 2) h) κ) (vnorm2 (vsc halfQ (vadd a a')))))) (M (qI 2) (vdot (vsc halfQ (vadd a a')) (vadd a' (vneg (vadd a (vsc h (vadd Nv (vneg (vsc κ (vsc halfQ (vadd a a')))))))))))) (N (vnorm2 a'))))) (M (M (qI 2) c) (A (vdot (vsc (qI 2) (vsc halfQ (vadd a a'))) (vadd a' (vneg (vadd a (vsc h (vadd Nv (vneg (vsc κ (vsc halfQ (vadd a a')))))))))) (N (M (qI 2) (vdot (vsc halfQ (vadd a a')) (vadd a' (vneg (vadd a (vsc h (vadd Nv (vneg (vsc κ (vsc halfQ (vadd a a'))))))))))))))) := by lib_ring
  rw [e, z1, z2]
  rw [eu] at y
  rw [eu]
  exact PpLip.nn_eq (by lib_ring) (ratPos.nn_add _ _ (ratPos.nn_add _ _ y (ratPos.nn_mul _ _ (ratPos.nn_sq c) par))
    (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ ex2 ex2) hc) hh) (ratPos.nn_mul _ _ hκ nm)))

end CNEnergyQ

#print axioms CNEnergyQ.mode_id
#print axioms CNEnergyQ.young_mode
#print axioms CNEnergyQ.ex2
#print axioms CNEnergyQ.vn_nn
#print axioms CNEnergyQ.dot_sc
#print axioms CNEnergyQ.uu_eq
#print axioms CNEnergyQ.par_mode
#print axioms CNEnergyQ.step_mode
