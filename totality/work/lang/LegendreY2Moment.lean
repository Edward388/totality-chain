/-
  lang/LegendreY2Moment — LGL Shimura step E10: the second moment of the traces over Y(2). For every prime p = 2 m + 3,
  with A(λ) = Σ_x χ(x(x − 1)(x − λ)) (#E_λ(F_p) = p + 1 + A(λ)):
      χ(−1)^2 = 1                                                                          (chi_m1_sq)
      Σ_(λ ≠ 0, 1) A(λ)^2 = (p − 3)(p + 1)                                                  (y2_moment)
  from Σ_λ A(λ)^2 = p^2 − 2 p − 1 (lang/LegendreMoment.legendre_moment) and the boundary values A(0) = −χ(−1),
  A(1) = −1 (lang/LegendreTotal): the trace distribution of the universal curve over the p − 2 points of Y(2)
  (lang/LegendreY2Count) has mean (1 + χ(−1))/(p − 2) (lang/LegendreTwistSum) and second moment (p − 3)(p + 1).
    chi_m1_sq, y2_moment
  Lean 4 core plus lang/LegendreTotal, lang/LegendreTwistSum; proofs by hand (lib_int), no axioms.
-/
import lang.LegendreTotal
import lang.LegendreTwistSum

namespace LegendreY2Moment

open FTAChain ZMod YMChain FiniteRecChain QChar ConicSum

variable (m : Nat)

theorem chi_m1_sq (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) : chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) * chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) = 1 := by
  have h := chi_mul m hpr ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)
  have e : (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) = (ring (2 * m + 1 + 1)).one := by lib_ring
  rw [e, chi_one m] at h
  exact h.symm

/-- **Σ_(λ ≠ 0, 1) A(λ)^2 = (p − 3)(p + 1).** -/
theorem y2_moment (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) :
    sumK LibInt.intR (fun l => (1 + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).zero + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).one) * (LegendreMoment.A m l * LegendreMoment.A m l)) (L m) = (((2 * m + 1 + 1 + 1 : Nat) : Int) - 3) * (((2 * m + 1 + 1 + 1 : Nat) : Int) + 1) := by
  have pt : ∀ l : Zp (2 * m + 1 + 1), (1 + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).zero + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).one) * (LegendreMoment.A m l * LegendreMoment.A m l)
      = (LegendreMoment.A m l * LegendreMoment.A m l) + (-1) * (delta LibInt.intR l (ring (2 * m + 1 + 1)).zero * (LegendreMoment.A m l * LegendreMoment.A m l)) + (-1) * (delta LibInt.intR l (ring (2 * m + 1 + 1)).one * (LegendreMoment.A m l * LegendreMoment.A m l)) := fun l => by
    lib_int
  rw [sumK_ext LibInt.intR _ _ pt (L m)]
  have hs1 := sumK_add LibInt.intR (fun l => (LegendreMoment.A m l * LegendreMoment.A m l) + (-1) * (delta LibInt.intR l (ring (2 * m + 1 + 1)).zero * (LegendreMoment.A m l * LegendreMoment.A m l)))
    (fun l => (-1) * (delta LibInt.intR l (ring (2 * m + 1 + 1)).one * (LegendreMoment.A m l * LegendreMoment.A m l))) (L m)
  have hs2 := sumK_add LibInt.intR (fun l => (LegendreMoment.A m l * LegendreMoment.A m l)) (fun l => (-1) * (delta LibInt.intR l (ring (2 * m + 1 + 1)).zero * (LegendreMoment.A m l * LegendreMoment.A m l))) (L m)
  have hm0 := (mul_sumK LibInt.intR (-1) (fun l => delta LibInt.intR l (ring (2 * m + 1 + 1)).zero * (LegendreMoment.A m l * LegendreMoment.A m l)) (L m)).symm
  have hm1 := (mul_sumK LibInt.intR (-1) (fun l => delta LibInt.intR l (ring (2 * m + 1 + 1)).one * (LegendreMoment.A m l * LegendreMoment.A m l)) (L m)).symm
  have hc := CMInert.complete_allZ (2 * m + 1 + 1) LibInt.intR
  have p0 : sumK LibInt.intR (fun l => delta LibInt.intR l (ring (2 * m + 1 + 1)).zero * (LegendreMoment.A m l * LegendreMoment.A m l)) (L m) = (LegendreMoment.A m (ring (2 * m + 1 + 1)).zero * LegendreMoment.A m (ring (2 * m + 1 + 1)).zero) :=
    pick LibInt.intR (L m) hc (fun l => (LegendreMoment.A m l * LegendreMoment.A m l)) (ring (2 * m + 1 + 1)).zero
  have p1 : sumK LibInt.intR (fun l => delta LibInt.intR l (ring (2 * m + 1 + 1)).one * (LegendreMoment.A m l * LegendreMoment.A m l)) (L m) = (LegendreMoment.A m (ring (2 * m + 1 + 1)).one * LegendreMoment.A m (ring (2 * m + 1 + 1)).one) :=
    pick LibInt.intR (L m) hc (fun l => (LegendreMoment.A m l * LegendreMoment.A m l)) (ring (2 * m + 1 + 1)).one
  have eA : sumK LibInt.intR (fun l => (LegendreMoment.A m l * LegendreMoment.A m l) + (-1) * (delta LibInt.intR l (ring (2 * m + 1 + 1)).zero * (LegendreMoment.A m l * LegendreMoment.A m l))) (L m)
      = sumK LibInt.intR (fun l => (LegendreMoment.A m l * LegendreMoment.A m l)) (L m) + (-1) * sumK LibInt.intR (fun l => delta LibInt.intR l (ring (2 * m + 1 + 1)).zero * (LegendreMoment.A m l * LegendreMoment.A m l)) (L m) :=
    hs2.trans (congrArg (fun y => sumK LibInt.intR (fun l => (LegendreMoment.A m l * LegendreMoment.A m l)) (L m) + y) hm0)
  have eB : sumK LibInt.intR (fun l => (LegendreMoment.A m l * LegendreMoment.A m l) + (-1) * (delta LibInt.intR l (ring (2 * m + 1 + 1)).zero * (LegendreMoment.A m l * LegendreMoment.A m l)) + (-1) * (delta LibInt.intR l (ring (2 * m + 1 + 1)).one * (LegendreMoment.A m l * LegendreMoment.A m l))) (L m)
      = sumK LibInt.intR (fun l => (LegendreMoment.A m l * LegendreMoment.A m l) + (-1) * (delta LibInt.intR l (ring (2 * m + 1 + 1)).zero * (LegendreMoment.A m l * LegendreMoment.A m l))) (L m) + (-1) * sumK LibInt.intR (fun l => delta LibInt.intR l (ring (2 * m + 1 + 1)).one * (LegendreMoment.A m l * LegendreMoment.A m l)) (L m) :=
    hs1.trans (congrArg (fun y => sumK LibInt.intR (fun l => (LegendreMoment.A m l * LegendreMoment.A m l) + (-1) * (delta LibInt.intR l (ring (2 * m + 1 + 1)).zero * (LegendreMoment.A m l * LegendreMoment.A m l))) (L m) + y) hm1)
  have hM : sumK LibInt.intR (fun l => (LegendreMoment.A m l * LegendreMoment.A m l)) (L m) = JacobMoment.P m * JacobMoment.P m + -(JacobMoment.P m + JacobMoment.P m) + -1 :=
    LegendreMoment.legendre_moment m hpr
  have hP : JacobMoment.P m = ((2 * m + 1 + 1 + 1 : Nat) : Int) := rfl
  rw [eB, eA, p0, p1, hM, hP, LegendreTotal.a_zero m hpr, LegendreTotal.a_one m hpr]
  have e2 : ((-1) * chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) * ((-1) * chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) = 1 := by
    have e3 : ((-1) * chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) * ((-1) * chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) = chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) * chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) := by lib_int
    rw [e3, chi_m1_sq m hpr]
  rw [e2]
  lib_int

end LegendreY2Moment

#print axioms LegendreY2Moment.chi_m1_sq
#print axioms LegendreY2Moment.y2_moment
