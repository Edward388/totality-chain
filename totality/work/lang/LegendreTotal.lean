/-
  lang/LegendreTotal — LGL Shimura step E10: the total point count of the universal Legendre curve over Y(2).
  For every prime p = 2 m + 3, with #E_λ(F_p) = p + 1 + A(λ), A(λ) = Σ_x χ(x(x − 1)(x − λ)) (lang/LegendreMoment):
      A(0) = −χ(−1),  A(1) = −1                                                                   (a_zero, a_one)
      Σ_(λ ≠ 0, 1) (p + 1 + A(λ)) = (p − 2)(p + 1) + 1 + χ(−1)                                     (total)
  using Σ_λ A(λ) = 0 (lang/LegendreMoment.sum_A). The points of the universal curve over the p − 2 points of Y(2)
  (lang/LegendreY2Count): the average #E_λ is p + 1 up to the boundary correction 1 + χ(−1).
    pt_zero, pt_one, a_zero, a_one, total
  Lean 4 core plus lang/LegendreMoment, lang/OrbCountGen; proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.LegendreMoment
import lang.OrbCountGen

namespace LegendreTotal

open FTAChain ZMod YMChain FiniteRecChain QChar ConicSum

variable (m : Nat)

theorem pt_zero (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (x : Zp (2 * m + 1 + 1)) :
    chi m ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one))) ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).zero))) = chi m ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) + ((-1) * chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) * delta LibInt.intR x (ring (2 * m + 1 + 1)).zero := by
  by_cases hx : x = (ring (2 * m + 1 + 1)).zero
  · rw [hx, OrbProdCnt.delta_self m]
    have e1 : (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).zero ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).zero ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one))) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).zero ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).zero)) = (ring (2 * m + 1 + 1)).zero := by lib_ring
    have e2 : (ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).zero ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) = ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) := by lib_ring
    rw [e1, e2, chi_zero m]
    lib_int
  · rw [OrbProdCnt.delta_ne m x _ hx]
    have e : (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one))) ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).zero)) = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) := by lib_ring
    rw [e, chi_mul m hpr, chi_sq m hpr x hx]
    lib_int

theorem pt_one (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (x : Zp (2 * m + 1 + 1)) :
    chi m ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one))) ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one))) = chi m x + (-1) * delta LibInt.intR x (ring (2 * m + 1 + 1)).one := by
  by_cases hx : x = (ring (2 * m + 1 + 1)).one
  · rw [hx, OrbProdCnt.delta_self m]
    have e1 : (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one))) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) = (ring (2 * m + 1 + 1)).zero := by lib_ring
    rw [e1, chi_zero m, chi_one m]
    lib_int
  · rw [OrbProdCnt.delta_ne m x _ hx]
    have hy : (ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) ≠ (ring (2 * m + 1 + 1)).zero := fun h => hx (by
      have e : x = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) (ring (2 * m + 1 + 1)).one := by lib_ring
      rw [e, h]
      lib_ring)
    have e : (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one))) ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one))) x := by lib_ring
    rw [e, chi_mul m hpr, chi_sq m hpr _ hy]
    lib_int

theorem shift_zero (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) : sumK LibInt.intR (fun x => chi m ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one))) (L m) = 0 :=
  (shift_sum m (chi m) ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)).trans (chi_sum m hpr)

/-- **A(0) = −χ(−1).** -/
theorem a_zero (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) : LegendreMoment.A m (ring (2 * m + 1 + 1)).zero = (-1) * chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) := by
  show sumK LibInt.intR (fun x => chi m ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one))) ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).zero)))) (L m) = _
  rw [sumK_ext LibInt.intR _ _ (fun x => pt_zero m hpr x) (L m)]
  have hs := sumK_add LibInt.intR (fun x => chi m ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one))) (fun x => ((-1) * chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) * delta LibInt.intR x (ring (2 * m + 1 + 1)).zero) (L m)
  have hm := (mul_sumK LibInt.intR ((-1) * chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) (fun x => delta LibInt.intR x (ring (2 * m + 1 + 1)).zero) (L m)).symm
  have e2 : sumK LibInt.intR (fun x => chi m ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) + ((-1) * chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) * delta LibInt.intR x (ring (2 * m + 1 + 1)).zero) (L m)
      = sumK LibInt.intR (fun x => chi m ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one))) (L m) + ((-1) * chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) * sumK LibInt.intR (fun x => delta LibInt.intR x (ring (2 * m + 1 + 1)).zero) (L m) :=
    hs.trans (congrArg (fun y => sumK LibInt.intR (fun x => chi m ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one))) (L m) + y) hm)
  have hc : sumK LibInt.intR (fun x => delta LibInt.intR x (ring (2 * m + 1 + 1)).zero) (L m) = 1 := CMInert.complete_allZ (2 * m + 1 + 1) LibInt.intR (ring (2 * m + 1 + 1)).zero
  rw [e2, shift_zero m hpr, hc]
  lib_int

/-- **A(1) = −1.** -/
theorem a_one (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) : LegendreMoment.A m (ring (2 * m + 1 + 1)).one = -1 := by
  show sumK LibInt.intR (fun x => chi m ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one))) ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)))) (L m) = _
  rw [sumK_ext LibInt.intR _ _ (fun x => pt_one m hpr x) (L m)]
  have hs := sumK_add LibInt.intR (fun x => chi m x) (fun x => (-1) * delta LibInt.intR x (ring (2 * m + 1 + 1)).one) (L m)
  have hm := (mul_sumK LibInt.intR (-1) (fun x => delta LibInt.intR x (ring (2 * m + 1 + 1)).one) (L m)).symm
  have e2 : sumK LibInt.intR (fun x => chi m x + (-1) * delta LibInt.intR x (ring (2 * m + 1 + 1)).one) (L m)
      = sumK LibInt.intR (fun x => chi m x) (L m) + (-1) * sumK LibInt.intR (fun x => delta LibInt.intR x (ring (2 * m + 1 + 1)).one) (L m) :=
    hs.trans (congrArg (fun y => sumK LibInt.intR (fun x => chi m x) (L m) + y) hm)
  have hc : sumK LibInt.intR (fun x => delta LibInt.intR x (ring (2 * m + 1 + 1)).one) (L m) = 1 := CMInert.complete_allZ (2 * m + 1 + 1) LibInt.intR (ring (2 * m + 1 + 1)).one
  have h0 : sumK LibInt.intR (fun x => chi m x) (L m) = 0 := chi_sum m hpr
  rw [e2, h0, hc]
  lib_int

/-- **Σ_(λ ≠ 0, 1) #E_λ(F_p) = (p − 2)(p + 1) + 1 + χ(−1).** -/
theorem total (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) :
    sumK LibInt.intR (fun l => (1 + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).zero + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).one) * (((2 * m + 1 + 1 + 1 : Nat) : Int) + 1 + LegendreMoment.A m l)) (L m) = (((2 * m + 1 + 1 + 1 : Nat) : Int) - 2) * (((2 * m + 1 + 1 + 1 : Nat) : Int) + 1) + 1 + chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) := by
  have pt : ∀ l : Zp (2 * m + 1 + 1), (1 + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).zero + (-1) * delta LibInt.intR l (ring (2 * m + 1 + 1)).one) * (((2 * m + 1 + 1 + 1 : Nat) : Int) + 1 + LegendreMoment.A m l)
      = (((2 * m + 1 + 1 + 1 : Nat) : Int) + 1 + LegendreMoment.A m l) + (-1) * (delta LibInt.intR l (ring (2 * m + 1 + 1)).zero * (((2 * m + 1 + 1 + 1 : Nat) : Int) + 1 + LegendreMoment.A m l)) + (-1) * (delta LibInt.intR l (ring (2 * m + 1 + 1)).one * (((2 * m + 1 + 1 + 1 : Nat) : Int) + 1 + LegendreMoment.A m l)) := fun l => by
    lib_int
  rw [sumK_ext LibInt.intR _ _ pt (L m)]
  have hs1 := sumK_add LibInt.intR (fun l => (((2 * m + 1 + 1 + 1 : Nat) : Int) + 1 + LegendreMoment.A m l) + (-1) * (delta LibInt.intR l (ring (2 * m + 1 + 1)).zero * (((2 * m + 1 + 1 + 1 : Nat) : Int) + 1 + LegendreMoment.A m l)))
    (fun l => (-1) * (delta LibInt.intR l (ring (2 * m + 1 + 1)).one * (((2 * m + 1 + 1 + 1 : Nat) : Int) + 1 + LegendreMoment.A m l))) (L m)
  have hs2 := sumK_add LibInt.intR (fun l => (((2 * m + 1 + 1 + 1 : Nat) : Int) + 1 + LegendreMoment.A m l)) (fun l => (-1) * (delta LibInt.intR l (ring (2 * m + 1 + 1)).zero * (((2 * m + 1 + 1 + 1 : Nat) : Int) + 1 + LegendreMoment.A m l))) (L m)
  have hm0 := (mul_sumK LibInt.intR (-1) (fun l => delta LibInt.intR l (ring (2 * m + 1 + 1)).zero * (((2 * m + 1 + 1 + 1 : Nat) : Int) + 1 + LegendreMoment.A m l)) (L m)).symm
  have hm1 := (mul_sumK LibInt.intR (-1) (fun l => delta LibInt.intR l (ring (2 * m + 1 + 1)).one * (((2 * m + 1 + 1 + 1 : Nat) : Int) + 1 + LegendreMoment.A m l)) (L m)).symm
  have hc := CMInert.complete_allZ (2 * m + 1 + 1) LibInt.intR
  have p0 : sumK LibInt.intR (fun l => delta LibInt.intR l (ring (2 * m + 1 + 1)).zero * (((2 * m + 1 + 1 + 1 : Nat) : Int) + 1 + LegendreMoment.A m l)) (L m) = (((2 * m + 1 + 1 + 1 : Nat) : Int) + 1 + LegendreMoment.A m (ring (2 * m + 1 + 1)).zero) :=
    pick LibInt.intR (L m) hc (fun l => (((2 * m + 1 + 1 + 1 : Nat) : Int) + 1 + LegendreMoment.A m l)) (ring (2 * m + 1 + 1)).zero
  have p1 : sumK LibInt.intR (fun l => delta LibInt.intR l (ring (2 * m + 1 + 1)).one * (((2 * m + 1 + 1 + 1 : Nat) : Int) + 1 + LegendreMoment.A m l)) (L m) = (((2 * m + 1 + 1 + 1 : Nat) : Int) + 1 + LegendreMoment.A m (ring (2 * m + 1 + 1)).one) :=
    pick LibInt.intR (L m) hc (fun l => (((2 * m + 1 + 1 + 1 : Nat) : Int) + 1 + LegendreMoment.A m l)) (ring (2 * m + 1 + 1)).one
  have hsA := sumK_add LibInt.intR (fun _ : Zp (2 * m + 1 + 1) => ((2 * m + 1 + 1 + 1 : Nat) : Int) + 1) (fun l => LegendreMoment.A m l) (L m)
  have eN : sumK LibInt.intR (fun l => (((2 * m + 1 + 1 + 1 : Nat) : Int) + 1 + LegendreMoment.A m l)) (L m) = sumK LibInt.intR (fun _ : Zp (2 * m + 1 + 1) => ((2 * m + 1 + 1 + 1 : Nat) : Int) + 1) (L m) + sumK LibInt.intR (fun l => LegendreMoment.A m l) (L m) := hsA
  have eA : sumK LibInt.intR (fun l => (((2 * m + 1 + 1 + 1 : Nat) : Int) + 1 + LegendreMoment.A m l) + (-1) * (delta LibInt.intR l (ring (2 * m + 1 + 1)).zero * (((2 * m + 1 + 1 + 1 : Nat) : Int) + 1 + LegendreMoment.A m l))) (L m)
      = sumK LibInt.intR (fun l => (((2 * m + 1 + 1 + 1 : Nat) : Int) + 1 + LegendreMoment.A m l)) (L m) + (-1) * sumK LibInt.intR (fun l => delta LibInt.intR l (ring (2 * m + 1 + 1)).zero * (((2 * m + 1 + 1 + 1 : Nat) : Int) + 1 + LegendreMoment.A m l)) (L m) :=
    hs2.trans (congrArg (fun y => sumK LibInt.intR (fun l => (((2 * m + 1 + 1 + 1 : Nat) : Int) + 1 + LegendreMoment.A m l)) (L m) + y) hm0)
  have eB : sumK LibInt.intR (fun l => (((2 * m + 1 + 1 + 1 : Nat) : Int) + 1 + LegendreMoment.A m l) + (-1) * (delta LibInt.intR l (ring (2 * m + 1 + 1)).zero * (((2 * m + 1 + 1 + 1 : Nat) : Int) + 1 + LegendreMoment.A m l)) + (-1) * (delta LibInt.intR l (ring (2 * m + 1 + 1)).one * (((2 * m + 1 + 1 + 1 : Nat) : Int) + 1 + LegendreMoment.A m l))) (L m)
      = sumK LibInt.intR (fun l => (((2 * m + 1 + 1 + 1 : Nat) : Int) + 1 + LegendreMoment.A m l) + (-1) * (delta LibInt.intR l (ring (2 * m + 1 + 1)).zero * (((2 * m + 1 + 1 + 1 : Nat) : Int) + 1 + LegendreMoment.A m l))) (L m) + (-1) * sumK LibInt.intR (fun l => delta LibInt.intR l (ring (2 * m + 1 + 1)).one * (((2 * m + 1 + 1 + 1 : Nat) : Int) + 1 + LegendreMoment.A m l)) (L m) :=
    hs1.trans (congrArg (fun y => sumK LibInt.intR (fun l => (((2 * m + 1 + 1 + 1 : Nat) : Int) + 1 + LegendreMoment.A m l) + (-1) * (delta LibInt.intR l (ring (2 * m + 1 + 1)).zero * (((2 * m + 1 + 1 + 1 : Nat) : Int) + 1 + LegendreMoment.A m l))) (L m) + y) hm1)
  rw [eB, eA, p0, p1, eN, OrbCountGen.sum_const m, LegendreMoment.sum_A m hpr, a_zero m hpr, a_one m hpr]
  lib_int

end LegendreTotal

#print axioms LegendreTotal.pt_zero
#print axioms LegendreTotal.pt_one
#print axioms LegendreTotal.shift_zero
#print axioms LegendreTotal.a_zero
#print axioms LegendreTotal.a_one
#print axioms LegendreTotal.total
