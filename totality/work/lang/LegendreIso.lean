/-
  lang/LegendreIso — LGL Shimura step, piece E10 (the S_3 action on the level-2 moduli is realised by explicit
  isomorphisms of curves). Write leg(λ, x) = x (x − 1)(x − λ) for the right side of the Legendre curve E_λ:
  y^2 = leg(λ, x). Then
      leg(λ, 1 − x) = −leg(1 − λ, x)                                            (leg_flip)
      λ μ = 1  ⇒  leg(λ, λ x) = λ^3 leg(μ, x)                                    (leg_inv)
  so x ↦ 1 − x identifies E_(1−λ) with the quadratic twist of E_λ by −1, and x ↦ λ x identifies E_(1/λ) with
  the quadratic twist of E_λ by λ (both become isomorphisms over the base extended by i, resp. by a square root of λ).
  On points: if y^2 = leg(1 − λ, x) then (−y^2) = leg(λ, 1 − x) (pt_flip); if y^2 = leg(μ, x) then
  (λ^2 y)^2 = λ (leg(λ, λ x)) (pt_inv).
    leg, leg_flip, leg_inv, pt_flip, pt_inv
  Lean 4 core plus lang/LegendreJ1728; proofs by hand (lib_ring), no axioms.
-/
import lang.LegendreJ1728

namespace LegendreIso

open DetChain LibRing

section
variable {R : Type} (K : CRing R)

/-- x (x − 1)(x − λ). -/
def leg (l x : R) : R := K.mul (K.mul x (K.add x (K.neg K.one))) (K.add x (K.neg l))

theorem leg_flip (l x : R) : leg K l (K.add K.one (K.neg x)) = K.neg (leg K (K.add K.one (K.neg l)) x) := by
  show K.mul (K.mul (K.add K.one (K.neg x)) (K.add (K.add K.one (K.neg x)) (K.neg K.one))) (K.add (K.add K.one (K.neg x)) (K.neg l))
    = K.neg (K.mul (K.mul x (K.add x (K.neg K.one))) (K.add x (K.neg (K.add K.one (K.neg l)))))
  lib_ring

theorem leg_inv (l m x : R) (h : K.mul l m = K.one) :
    leg K l (K.mul l x) = K.mul (K.mul l (K.mul l l)) (leg K m x) := by
  show K.mul (K.mul (K.mul l x) (K.add (K.mul l x) (K.neg K.one))) (K.add (K.mul l x) (K.neg l))
    = K.mul (K.mul l (K.mul l l)) (K.mul (K.mul x (K.add x (K.neg K.one))) (K.add x (K.neg m)))
  have e : K.mul (K.mul l (K.mul l l)) (K.mul (K.mul x (K.add x (K.neg K.one))) (K.add x (K.neg m)))
      = K.mul (K.mul (K.mul l x) (K.add (K.mul l x) (K.neg (K.mul l m)))) (K.add (K.mul l x) (K.neg l)) := by lib_ring
  rw [e, h]

/-- points of E_(1−λ) map to points of the −1 twist of E_λ. -/
theorem pt_flip (l x y : R) (h : K.mul y y = leg K (K.add K.one (K.neg l)) x) :
    K.neg (K.mul y y) = leg K l (K.add K.one (K.neg x)) := by
  rw [leg_flip K l x, h]

/-- points of E_(1/λ) map to points of the λ twist of E_λ: (λ^2 y)^2 = λ · leg(λ, λ x). -/
theorem pt_inv (l m x y : R) (hlm : K.mul l m = K.one) (h : K.mul y y = leg K m x) :
    K.mul (K.mul (K.mul l l) y) (K.mul (K.mul l l) y) = K.mul l (leg K l (K.mul l x)) := by
  rw [leg_inv K l m x hlm, ← h]
  lib_ring

end

end LegendreIso

#print axioms LegendreIso.leg
#print axioms LegendreIso.leg_flip
#print axioms LegendreIso.leg_inv
#print axioms LegendreIso.pt_flip
#print axioms LegendreIso.pt_inv
