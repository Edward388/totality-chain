/-
  lang/LegendreY2Sq — LGL Shimura step E10: the second moment of the point counts over Y(2). For every prime p = 2 m + 3,
  with #E_λ(F_p) = p + 1 + A(λ):
      Σ_(λ ≠ 0, 1) #E_λ(F_p)^2 = (p − 2)(p + 1)^2 + 2 (p + 1)(1 + χ(−1)) + (p − 3)(p + 1)        (count_sq)
  combining the count of Y(2) (lang/LegendreY2Count), the first moment Σ A = 1 + χ(−1) (lang/LegendreTwistSum) and the
  second moment Σ A^2 = (p − 3)(p + 1) (lang/LegendreY2Moment).
    split, count_sq
  Lean 4 core plus lang/LegendreY2Moment; proofs by hand (lib_int), no axioms.
-/
import lang.LegendreY2Moment

namespace LegendreY2Sq

open FTAChain ZMod YMChain FiniteRecChain QChar ConicSum

variable (m : Nat)

theorem split (l : Zp (2 * m + 1 + 1)) : (1 + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).zero + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).one) * ((((2 * m + 1 + 1 + 1 : Nat) : Int) + 1 + LegendreMoment.A m l) * (((2 * m + 1 + 1 + 1 : Nat) : Int) + 1 + LegendreMoment.A m l))
    = ((((2 * m + 1 + 1 + 1 : Nat) : Int) + 1) * (((2 * m + 1 + 1 + 1 : Nat) : Int) + 1)) * (1 + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).zero + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).one) + (2 * (((2 * m + 1 + 1 + 1 : Nat) : Int) + 1)) * ((1 + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).zero + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).one) * LegendreMoment.A m l) + (1 + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).zero + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).one) * (LegendreMoment.A m l * LegendreMoment.A m l) := by
  lib_int

/-- **Σ_(λ ≠ 0, 1) #E_λ^2 = (p − 2)(p + 1)^2 + 2 (p + 1)(1 + χ(−1)) + (p − 3)(p + 1).** -/
theorem count_sq (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) :
    sumK LibInt.intR (fun l => (1 + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).zero + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).one) * ((((2 * m + 1 + 1 + 1 : Nat) : Int) + 1 + LegendreMoment.A m l) * (((2 * m + 1 + 1 + 1 : Nat) : Int) + 1 + LegendreMoment.A m l))) (L m) = (((2 * m + 1 + 1 + 1 : Nat) : Int) - 2) * ((((2 * m + 1 + 1 + 1 : Nat) : Int) + 1) * (((2 * m + 1 + 1 + 1 : Nat) : Int) + 1)) + (2 * (((2 * m + 1 + 1 + 1 : Nat) : Int) + 1)) * (1 + chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) + (((2 * m + 1 + 1 + 1 : Nat) : Int) - 3) * (((2 * m + 1 + 1 + 1 : Nat) : Int) + 1) := by
  rw [sumK_ext LibInt.intR _ _ (fun l => split m l) (L m)]
  have hs1 := sumK_add LibInt.intR (fun l => ((((2 * m + 1 + 1 + 1 : Nat) : Int) + 1) * (((2 * m + 1 + 1 + 1 : Nat) : Int) + 1)) * (1 + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).zero + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).one) + (2 * (((2 * m + 1 + 1 + 1 : Nat) : Int) + 1)) * ((1 + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).zero + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).one) * LegendreMoment.A m l)) (fun l => (1 + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).zero + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).one) * (LegendreMoment.A m l * LegendreMoment.A m l)) (L m)
  have hs2 := sumK_add LibInt.intR (fun l => ((((2 * m + 1 + 1 + 1 : Nat) : Int) + 1) * (((2 * m + 1 + 1 + 1 : Nat) : Int) + 1)) * (1 + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).zero + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).one)) (fun l => (2 * (((2 * m + 1 + 1 + 1 : Nat) : Int) + 1)) * ((1 + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).zero + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).one) * LegendreMoment.A m l)) (L m)
  have hm1 := (mul_sumK LibInt.intR ((((2 * m + 1 + 1 + 1 : Nat) : Int) + 1) * (((2 * m + 1 + 1 + 1 : Nat) : Int) + 1)) (fun l => (1 + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).zero + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).one)) (L m)).symm
  have hm2 := (mul_sumK LibInt.intR (2 * (((2 * m + 1 + 1 + 1 : Nat) : Int) + 1)) (fun l => (1 + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).zero + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).one) * LegendreMoment.A m l) (L m)).symm
  have eA : sumK LibInt.intR (fun l => ((((2 * m + 1 + 1 + 1 : Nat) : Int) + 1) * (((2 * m + 1 + 1 + 1 : Nat) : Int) + 1)) * (1 + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).zero + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).one) + (2 * (((2 * m + 1 + 1 + 1 : Nat) : Int) + 1)) * ((1 + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).zero + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).one) * LegendreMoment.A m l)) (L m)
      = ((((2 * m + 1 + 1 + 1 : Nat) : Int) + 1) * (((2 * m + 1 + 1 + 1 : Nat) : Int) + 1)) * sumK LibInt.intR (fun l => (1 + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).zero + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).one)) (L m) + (2 * (((2 * m + 1 + 1 + 1 : Nat) : Int) + 1)) * sumK LibInt.intR (fun l => (1 + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).zero + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).one) * LegendreMoment.A m l) (L m) :=
    hs2.trans (congr (congrArg (fun x y => x + y) hm1) hm2)
  have eB : sumK LibInt.intR (fun l => ((((2 * m + 1 + 1 + 1 : Nat) : Int) + 1) * (((2 * m + 1 + 1 + 1 : Nat) : Int) + 1)) * (1 + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).zero + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).one) + (2 * (((2 * m + 1 + 1 + 1 : Nat) : Int) + 1)) * ((1 + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).zero + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).one) * LegendreMoment.A m l) + (1 + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).zero + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).one) * (LegendreMoment.A m l * LegendreMoment.A m l)) (L m)
      = sumK LibInt.intR (fun l => ((((2 * m + 1 + 1 + 1 : Nat) : Int) + 1) * (((2 * m + 1 + 1 + 1 : Nat) : Int) + 1)) * (1 + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).zero + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).one) + (2 * (((2 * m + 1 + 1 + 1 : Nat) : Int) + 1)) * ((1 + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).zero + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).one) * LegendreMoment.A m l)) (L m) + sumK LibInt.intR (fun l => (1 + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).zero + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).one) * (LegendreMoment.A m l * LegendreMoment.A m l)) (L m) := hs1
  rw [eB, eA, LegendreY2Count.y2_count m, LegendreTwistSum.a_sum m hpr, LegendreY2Moment.y2_moment m hpr]
  lib_int

end LegendreY2Sq

#print axioms LegendreY2Sq.split
#print axioms LegendreY2Sq.count_sq
