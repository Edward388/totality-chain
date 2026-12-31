/-
  lang/LegendreY2Twisted — LGL Shimura step E10: the trace twisted by χ(λ) over Y(2). For every prime p = 2 m + 3, with
  A(λ) = Σ_x χ(x(x − 1)(x − λ)):
      Σ_(λ ≠ 0, 1) χ(λ) A(λ) = 1 + χ(−1)                                                    (y2_twisted)
  from Σ_λ χ(λ) A(λ) = χ(−1) (lang/LegendreMoment.twisted_sum), χ(0) = 0 and χ(1) A(1) = −1 (lang/LegendreTotal):
  the twist λ ↦ χ(λ) of the family over Y(2) has the same first moment as the family itself (lang/LegendreTwistSum.a_sum).
    y2_twisted
  Lean 4 core plus lang/LegendreTotal; proofs by hand (lib_int), no axioms.
-/
import lang.LegendreTotal

namespace LegendreY2Twisted

open FTAChain ZMod YMChain FiniteRecChain QChar ConicSum

variable (m : Nat)

/-- **Σ_(λ ≠ 0, 1) χ(λ) A(λ) = 1 + χ(−1).** -/
theorem y2_twisted (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) :
    sumK LibInt.intR (fun l => (1 + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).zero + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).one) * (chi m l * LegendreMoment.A m l)) (L m) = 1 + chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) := by
  have pt : ∀ l : Zp (2 * m + 1 + 1), (1 + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).zero + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).one) * (chi m l * LegendreMoment.A m l)
      = (chi m l * LegendreMoment.A m l) + (-1) * (delta LibInt.intR l (ring (2 * m + 1 + 1)).zero * (chi m l * LegendreMoment.A m l)) + (-1) * (delta LibInt.intR l (ring (2 * m + 1 + 1)).one * (chi m l * LegendreMoment.A m l)) := fun l => by
    lib_int
  rw [sumK_ext LibInt.intR _ _ pt (L m)]
  have hs1 := sumK_add LibInt.intR (fun l => (chi m l * LegendreMoment.A m l) + (-1) * (delta LibInt.intR l (ring (2 * m + 1 + 1)).zero * (chi m l * LegendreMoment.A m l)))
    (fun l => (-1) * (delta LibInt.intR l (ring (2 * m + 1 + 1)).one * (chi m l * LegendreMoment.A m l))) (L m)
  have hs2 := sumK_add LibInt.intR (fun l => (chi m l * LegendreMoment.A m l)) (fun l => (-1) * (delta LibInt.intR l (ring (2 * m + 1 + 1)).zero * (chi m l * LegendreMoment.A m l))) (L m)
  have hm0 := (mul_sumK LibInt.intR (-1) (fun l => delta LibInt.intR l (ring (2 * m + 1 + 1)).zero * (chi m l * LegendreMoment.A m l)) (L m)).symm
  have hm1 := (mul_sumK LibInt.intR (-1) (fun l => delta LibInt.intR l (ring (2 * m + 1 + 1)).one * (chi m l * LegendreMoment.A m l)) (L m)).symm
  have hc := CMInert.complete_allZ (2 * m + 1 + 1) LibInt.intR
  have p0 : sumK LibInt.intR (fun l => delta LibInt.intR l (ring (2 * m + 1 + 1)).zero * (chi m l * LegendreMoment.A m l)) (L m) = (chi m (ring (2 * m + 1 + 1)).zero * LegendreMoment.A m (ring (2 * m + 1 + 1)).zero) :=
    pick LibInt.intR (L m) hc (fun l => (chi m l * LegendreMoment.A m l)) (ring (2 * m + 1 + 1)).zero
  have p1 : sumK LibInt.intR (fun l => delta LibInt.intR l (ring (2 * m + 1 + 1)).one * (chi m l * LegendreMoment.A m l)) (L m) = (chi m (ring (2 * m + 1 + 1)).one * LegendreMoment.A m (ring (2 * m + 1 + 1)).one) :=
    pick LibInt.intR (L m) hc (fun l => (chi m l * LegendreMoment.A m l)) (ring (2 * m + 1 + 1)).one
  have eA : sumK LibInt.intR (fun l => (chi m l * LegendreMoment.A m l) + (-1) * (delta LibInt.intR l (ring (2 * m + 1 + 1)).zero * (chi m l * LegendreMoment.A m l))) (L m)
      = sumK LibInt.intR (fun l => (chi m l * LegendreMoment.A m l)) (L m) + (-1) * sumK LibInt.intR (fun l => delta LibInt.intR l (ring (2 * m + 1 + 1)).zero * (chi m l * LegendreMoment.A m l)) (L m) :=
    hs2.trans (congrArg (fun y => sumK LibInt.intR (fun l => (chi m l * LegendreMoment.A m l)) (L m) + y) hm0)
  have eB : sumK LibInt.intR (fun l => (chi m l * LegendreMoment.A m l) + (-1) * (delta LibInt.intR l (ring (2 * m + 1 + 1)).zero * (chi m l * LegendreMoment.A m l)) + (-1) * (delta LibInt.intR l (ring (2 * m + 1 + 1)).one * (chi m l * LegendreMoment.A m l))) (L m)
      = sumK LibInt.intR (fun l => (chi m l * LegendreMoment.A m l) + (-1) * (delta LibInt.intR l (ring (2 * m + 1 + 1)).zero * (chi m l * LegendreMoment.A m l))) (L m) + (-1) * sumK LibInt.intR (fun l => delta LibInt.intR l (ring (2 * m + 1 + 1)).one * (chi m l * LegendreMoment.A m l)) (L m) :=
    hs1.trans (congrArg (fun y => sumK LibInt.intR (fun l => (chi m l * LegendreMoment.A m l) + (-1) * (delta LibInt.intR l (ring (2 * m + 1 + 1)).zero * (chi m l * LegendreMoment.A m l))) (L m) + y) hm1)
  rw [eB, eA, p0, p1, LegendreMoment.twisted_sum m hpr, chi_zero m, chi_one m, LegendreTotal.a_one m hpr]
  lib_int

end LegendreY2Twisted

#print axioms LegendreY2Twisted.y2_twisted
