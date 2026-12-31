/-
  lang/LegendreHalfL — LGL Shimura step E10 (the halves of (1, 0) and (λ, 0) on the Legendre curve). On
  y^2 = x(x − 1)(x − λ) = x^3 − (1 + λ) x^2 + λ x the other two points of order 2 are roots of the cubic
  (a6_one, a6_lam), with A_4 = 1 − λ at e = 1 and A_4 = λ(λ − 1) at e = λ, so by lang/LegendreHalfE
      (x − 1)^2 = 1 − λ        ⇒  2P = (1, 0)                                                      (half_one)
      (x − λ)^2 = λ^2 − λ      ⇒  2P = (λ, 0)                                                      (half_lam)
  together with lang/LegendreHalf ((0, 0), x^2 = λ) all of E[4] above E[2] is defined over F(√λ, √(1 − λ), √(λ^2 − λ), …).
    a6_one, a6_lam, half_one, half_lam
  Lean 4 core plus lang/LegendreHalfE; proofs by hand (lib_ring), no axioms.
-/
import lang.LegendreHalfE

namespace LegendreHalfL

open DetChain LibRing ChordThird LegendreHalfE

section
variable {R : Type} (K : CRing R)

/-- 1 is a root of x^3 − (1 + λ) x^2 + λ x. -/
theorem a6_one (l : R) : (K.neg (K.add (K.add (K.mul K.one (K.mul K.one K.one)) (K.mul (K.neg (K.add K.one l)) (K.mul K.one K.one))) (K.mul l K.one))) = K.zero := by lib_ring

/-- λ is a root of x^3 − (1 + λ) x^2 + λ x. -/
theorem a6_lam (l : R) : (K.neg (K.add (K.add (K.mul l (K.mul l l)) (K.mul (K.neg (K.add K.one l)) (K.mul l l))) (K.mul l l))) = K.zero := by lib_ring

/-- **(x − 1)^2 = 1 − λ gives 2P = (1, 0).** -/
theorem half_one (l x y d : R) (hy : K.mul y y = gc K (K.neg (K.add K.one l)) l K.zero x)
    (hd : K.mul (K.add y y) d = K.one) (hx : K.mul (K.add x (K.neg K.one)) (K.add x (K.neg K.one)) = K.add K.one (K.neg l)) :
    K.add (K.add (K.add (K.mul (K.mul (K.add (K.add (K.mul (K.add (K.add K.one K.one) K.one) (K.mul x x)) (K.mul (K.add (K.neg (K.add K.one l)) (K.neg (K.add K.one l))) x)) l) d) (K.mul (K.add (K.add (K.mul (K.add (K.add K.one K.one) K.one) (K.mul x x)) (K.mul (K.add (K.neg (K.add K.one l)) (K.neg (K.add K.one l))) x)) l) d)) (K.neg (K.neg (K.add K.one l)))) (K.neg (K.add x x))) (K.neg K.one) = K.zero := by
  have hy' : K.mul y y = gc K (K.neg (K.add K.one l)) l (K.neg (K.add (K.add (K.mul K.one (K.mul K.one K.one)) (K.mul (K.neg (K.add K.one l)) (K.mul K.one K.one))) (K.mul l K.one))) x := by
    rw [a6_one K l]
    exact hy
  have hx' : K.mul (K.add x (K.neg K.one)) (K.add x (K.neg K.one)) = (K.add (K.add (K.mul (K.add (K.add K.one K.one) K.one) (K.mul K.one K.one)) (K.mul (K.add (K.neg (K.add K.one l)) (K.neg (K.add K.one l))) K.one)) l) := by
    rw [hx]
    lib_ring
  exact half_e K (K.neg (K.add K.one l)) l K.one x y d hy' hd hx'

/-- **(x − λ)^2 = λ^2 − λ gives 2P = (λ, 0).** -/
theorem half_lam (l x y d : R) (hy : K.mul y y = gc K (K.neg (K.add K.one l)) l K.zero x)
    (hd : K.mul (K.add y y) d = K.one) (hx : K.mul (K.add x (K.neg l)) (K.add x (K.neg l)) = K.add (K.mul l l) (K.neg l)) :
    K.add (K.add (K.add (K.mul (K.mul (K.add (K.add (K.mul (K.add (K.add K.one K.one) K.one) (K.mul x x)) (K.mul (K.add (K.neg (K.add K.one l)) (K.neg (K.add K.one l))) x)) l) d) (K.mul (K.add (K.add (K.mul (K.add (K.add K.one K.one) K.one) (K.mul x x)) (K.mul (K.add (K.neg (K.add K.one l)) (K.neg (K.add K.one l))) x)) l) d)) (K.neg (K.neg (K.add K.one l)))) (K.neg (K.add x x))) (K.neg l) = K.zero := by
  have hy' : K.mul y y = gc K (K.neg (K.add K.one l)) l (K.neg (K.add (K.add (K.mul l (K.mul l l)) (K.mul (K.neg (K.add K.one l)) (K.mul l l))) (K.mul l l))) x := by
    rw [a6_lam K l]
    exact hy
  have hx' : K.mul (K.add x (K.neg l)) (K.add x (K.neg l)) = (K.add (K.add (K.mul (K.add (K.add K.one K.one) K.one) (K.mul l l)) (K.mul (K.add (K.neg (K.add K.one l)) (K.neg (K.add K.one l))) l)) l) := by
    rw [hx]
    lib_ring
  exact half_e K (K.neg (K.add K.one l)) l l x y d hy' hd hx'

end

end LegendreHalfL

#print axioms LegendreHalfL.a6_one
#print axioms LegendreHalfL.a6_lam
#print axioms LegendreHalfL.half_one
#print axioms LegendreHalfL.half_lam
