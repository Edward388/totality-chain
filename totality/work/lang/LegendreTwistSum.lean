/-
  lang/LegendreTwistSum — LGL Shimura step E10: the quadratic twists over Y(2). For every prime p = 2 m + 3, with
  A(λ) = Σ_x χ(x(x − 1)(x − λ)) (#E_λ = p + 1 + A(λ)) and a twist by c with χ(c) = −1 (#E^c_λ = p + 1 − A(λ)):
      Σ_(λ ≠ 0, 1) A(λ) = 1 + χ(−1)                                                                (a_sum)
      Σ_(λ ≠ 0, 1) (p + 1 + χ(c) A(λ)) = (p − 2)(p + 1) − 1 − χ(−1)   for χ(c) = −1                 (twist_total)
      Σ_(λ ≠ 0, 1) (#E_λ + #E^c_λ) = 2 (p − 2)(p + 1)                                               (pair_total)
  so the traces cancel between each curve and its twist: the count over Y(2) with both twists is twice the count of
  P^1-points of the fibres, the form of the Langlands–Kottwitz count in which the trace terms drop out.
    a_sum, twist_total, pair_total
  Lean 4 core plus lang/LegendreTotal, lang/LegendreY2Count; proofs by hand (lib_int), no axioms.
-/
import lang.LegendreTotal
import lang.LegendreY2Count

namespace LegendreTwistSum

open FTAChain ZMod YMChain FiniteRecChain QChar ConicSum

variable (m : Nat)

/-- **Σ_(λ ≠ 0, 1) A(λ) = 1 + χ(−1).** -/
theorem a_sum (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) :
    sumK LibInt.intR (fun l => (1 + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).zero + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).one) * LegendreMoment.A m l) (L m) = 1 + chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) := by
  have pt : ∀ l : Zp (2 * m + 1 + 1), (1 + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).zero + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).one) * LegendreMoment.A m l
      = LegendreMoment.A m l + (-1) * (delta LibInt.intR l (ring (2 * m + 1 + 1)).zero * LegendreMoment.A m l) + (-1) * (delta LibInt.intR l (ring (2 * m + 1 + 1)).one * LegendreMoment.A m l) := fun l => by
    lib_int
  rw [sumK_ext LibInt.intR _ _ pt (L m)]
  have hs1 := sumK_add LibInt.intR (fun l => LegendreMoment.A m l + (-1) * (delta LibInt.intR l (ring (2 * m + 1 + 1)).zero * LegendreMoment.A m l))
    (fun l => (-1) * (delta LibInt.intR l (ring (2 * m + 1 + 1)).one * LegendreMoment.A m l)) (L m)
  have hs2 := sumK_add LibInt.intR (fun l => LegendreMoment.A m l) (fun l => (-1) * (delta LibInt.intR l (ring (2 * m + 1 + 1)).zero * LegendreMoment.A m l)) (L m)
  have hm0 := (mul_sumK LibInt.intR (-1) (fun l => delta LibInt.intR l (ring (2 * m + 1 + 1)).zero * LegendreMoment.A m l) (L m)).symm
  have hm1 := (mul_sumK LibInt.intR (-1) (fun l => delta LibInt.intR l (ring (2 * m + 1 + 1)).one * LegendreMoment.A m l) (L m)).symm
  have hc := CMInert.complete_allZ (2 * m + 1 + 1) LibInt.intR
  have p0 : sumK LibInt.intR (fun l => delta LibInt.intR l (ring (2 * m + 1 + 1)).zero * LegendreMoment.A m l) (L m) = LegendreMoment.A m (ring (2 * m + 1 + 1)).zero :=
    pick LibInt.intR (L m) hc (fun l => LegendreMoment.A m l) (ring (2 * m + 1 + 1)).zero
  have p1 : sumK LibInt.intR (fun l => delta LibInt.intR l (ring (2 * m + 1 + 1)).one * LegendreMoment.A m l) (L m) = LegendreMoment.A m (ring (2 * m + 1 + 1)).one :=
    pick LibInt.intR (L m) hc (fun l => LegendreMoment.A m l) (ring (2 * m + 1 + 1)).one
  have eA : sumK LibInt.intR (fun l => LegendreMoment.A m l + (-1) * (delta LibInt.intR l (ring (2 * m + 1 + 1)).zero * LegendreMoment.A m l)) (L m)
      = sumK LibInt.intR (fun l => LegendreMoment.A m l) (L m) + (-1) * sumK LibInt.intR (fun l => delta LibInt.intR l (ring (2 * m + 1 + 1)).zero * LegendreMoment.A m l) (L m) :=
    hs2.trans (congrArg (fun y => sumK LibInt.intR (fun l => LegendreMoment.A m l) (L m) + y) hm0)
  have eB : sumK LibInt.intR (fun l => LegendreMoment.A m l + (-1) * (delta LibInt.intR l (ring (2 * m + 1 + 1)).zero * LegendreMoment.A m l) + (-1) * (delta LibInt.intR l (ring (2 * m + 1 + 1)).one * LegendreMoment.A m l)) (L m)
      = sumK LibInt.intR (fun l => LegendreMoment.A m l + (-1) * (delta LibInt.intR l (ring (2 * m + 1 + 1)).zero * LegendreMoment.A m l)) (L m) + (-1) * sumK LibInt.intR (fun l => delta LibInt.intR l (ring (2 * m + 1 + 1)).one * LegendreMoment.A m l) (L m) :=
    hs1.trans (congrArg (fun y => sumK LibInt.intR (fun l => LegendreMoment.A m l + (-1) * (delta LibInt.intR l (ring (2 * m + 1 + 1)).zero * LegendreMoment.A m l)) (L m) + y) hm1)
  rw [eB, eA, p0, p1, LegendreMoment.sum_A m hpr, LegendreTotal.a_zero m hpr, LegendreTotal.a_one m hpr]
  lib_int

/-- **the twist by c with χ(c) = −1: Σ_(λ ≠ 0, 1) #E^c_λ = (p − 2)(p + 1) − 1 − χ(−1).** -/
theorem twist_total (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (c : Zp (2 * m + 1 + 1)) (hc : chi m c = -1) :
    sumK LibInt.intR (fun l => (1 + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).zero + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).one) * (((2 * m + 1 + 1 + 1 : Nat) : Int) + 1 + chi m c * LegendreMoment.A m l)) (L m)
      = (((2 * m + 1 + 1 + 1 : Nat) : Int) - 2) * (((2 * m + 1 + 1 + 1 : Nat) : Int) + 1) - 1 - chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) := by
  have pt : ∀ l : Zp (2 * m + 1 + 1), (1 + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).zero + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).one) * (((2 * m + 1 + 1 + 1 : Nat) : Int) + 1 + chi m c * LegendreMoment.A m l)
      = (((2 * m + 1 + 1 + 1 : Nat) : Int) + 1) * (1 + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).zero + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).one) + chi m c * ((1 + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).zero + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).one) * LegendreMoment.A m l) := fun l => by
    lib_int
  rw [sumK_ext LibInt.intR _ _ pt (L m)]
  have hs := sumK_add LibInt.intR (fun l => (((2 * m + 1 + 1 + 1 : Nat) : Int) + 1) * (1 + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).zero + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).one)) (fun l => chi m c * ((1 + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).zero + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).one) * LegendreMoment.A m l)) (L m)
  have hm1 := (mul_sumK LibInt.intR (((2 * m + 1 + 1 + 1 : Nat) : Int) + 1) (fun l => (1 + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).zero + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).one)) (L m)).symm
  have hm2 := (mul_sumK LibInt.intR (chi m c) (fun l => (1 + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).zero + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).one) * LegendreMoment.A m l) (L m)).symm
  have e : sumK LibInt.intR (fun l => (((2 * m + 1 + 1 + 1 : Nat) : Int) + 1) * (1 + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).zero + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).one) + chi m c * ((1 + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).zero + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).one) * LegendreMoment.A m l)) (L m)
      = (((2 * m + 1 + 1 + 1 : Nat) : Int) + 1) * sumK LibInt.intR (fun l => (1 + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).zero + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).one)) (L m) + chi m c * sumK LibInt.intR (fun l => (1 + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).zero + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).one) * LegendreMoment.A m l) (L m) := by
    have e1 : sumK LibInt.intR (fun l => (((2 * m + 1 + 1 + 1 : Nat) : Int) + 1) * (1 + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).zero + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).one) + chi m c * ((1 + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).zero + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).one) * LegendreMoment.A m l)) (L m)
        = sumK LibInt.intR (fun l => (((2 * m + 1 + 1 + 1 : Nat) : Int) + 1) * (1 + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).zero + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).one)) (L m) + sumK LibInt.intR (fun l => chi m c * ((1 + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).zero + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).one) * LegendreMoment.A m l)) (L m) := hs
    rw [e1]
    exact congr (congrArg (fun x y => x + y) hm1) hm2
  have hy : sumK LibInt.intR (fun l => (1 + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).zero + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).one)) (L m) = ((2 * m + 1 + 1 + 1 : Nat) : Int) - 2 := LegendreY2Count.y2_count m
  rw [e, hy, a_sum m hpr, hc]
  lib_int

/-- **Σ_(λ ≠ 0, 1) (#E_λ + #E^c_λ) = 2 (p − 2)(p + 1).** -/
theorem pair_total (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (c : Zp (2 * m + 1 + 1)) (hc : chi m c = -1) :
    sumK LibInt.intR (fun l => (1 + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).zero + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).one) * (((2 * m + 1 + 1 + 1 : Nat) : Int) + 1 + LegendreMoment.A m l)) (L m)
      + sumK LibInt.intR (fun l => (1 + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).zero + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).one) * (((2 * m + 1 + 1 + 1 : Nat) : Int) + 1 + chi m c * LegendreMoment.A m l)) (L m)
      = 2 * ((((2 * m + 1 + 1 + 1 : Nat) : Int) - 2) * (((2 * m + 1 + 1 + 1 : Nat) : Int) + 1)) := by
  rw [LegendreTotal.total m hpr, twist_total m hpr c hc]
  lib_int

end LegendreTwistSum

#print axioms LegendreTwistSum.a_sum
#print axioms LegendreTwistSum.twist_total
#print axioms LegendreTwistSum.pair_total
