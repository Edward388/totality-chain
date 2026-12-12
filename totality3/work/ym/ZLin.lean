/-
  ym/ZLin — T45C-g5 step c2: the truncated Wilson integral Z_N of stmt/clay/WilsonG is linear in the observable,
      Z_N(X + Y) = Z_N(X) + Z_N(Y),   Z_N(a · X) = a · Z_N(X),
  the expansion used for the quadratic form Z_N((xA + yB) · θ(xA + yB)) of the Cauchy–Schwarz step.
  Lean 4 core only, no axioms.
-/
import ym.PlaqShift

namespace ZLin

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem HaarGenP

theorem sumR_mulL (a : Q) (f : Nat → Q) : ∀ n,
    ExpProdE.sumR ratR (fun k => ratR.mul a (f k)) n = ratR.mul a (ExpProdE.sumR ratR f n)
  | 0 => by show ratR.zero = ratR.mul a ratR.zero; lib_ring
  | n + 1 => by
    show ratR.add (ExpProdE.sumR ratR (fun k => ratR.mul a (f k)) n) (ratR.mul a (f n)) =
      ratR.mul a (ratR.add (ExpProdE.sumR ratR f n) (f n))
    rw [sumR_mulL a f n]
    generalize ExpProdE.sumR ratR f n = s; generalize f n = x
    lib_ring

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
/-- **Z_N is additive** -/
theorem zng_add (H : Nat) (β : Q) (X Y : MP) (N : Nat) :
    ZNG G h H β (mpAdd X Y) N = ratR.add (ZNG G h H β X N) (ZNG G h H β Y N) := by
  unfold ZNG
  rw [WilsonMatch.sumTo_sumR, WilsonMatch.sumTo_sumR, WilsonMatch.sumTo_sumR, ← ExpProdE.sumR_add ratR]
  refine ExpProdE.sumR_ext ratR _ _ (fun j => ?_) (N + 1)
  show mulQ _ (integG G h H (mpMul (mpAdd X Y) (mpPow (wilsonSumG G H) j))) =
    ratR.add (mulQ _ (integG G h H (mpMul X (mpPow (wilsonSumG G H) j))))
      (mulQ _ (integG G h H (mpMul Y (mpPow (wilsonSumG G H) j))))
  have pe : PEq (mpMul (mpAdd X Y) (mpPow (wilsonSumG G H) j))
      (mpAdd (mpMul X (mpPow (wilsonSumG G H) j)) (mpMul Y (mpPow (wilsonSumG G H) j))) := fun ρ => by
    rw [evP_mul, evP_add, evP_add, evP_mul, evP_mul]
    generalize evP ρ X = x; generalize evP ρ Y = y; generalize evP ρ (mpPow (wilsonSumG G H) j) = p
    q_ring
  rw [integG_eq, integG_eq, integG_eq, integN_peq G h hh _ _ _ pe, HaarGenS.integN_app G h]
  generalize integN G h (nLinks H) (mpMul X (mpPow (wilsonSumG G H) j)) = a
  generalize integN G h (nLinks H) (mpMul Y (mpPow (wilsonSumG G H) j)) = b
  generalize qdiv (qpow β j) (qN (factN j)) = c
  q_ring

include hh in
/-- **Z_N is homogeneous** -/
theorem zng_smul (H : Nat) (β : Q) (a : Q) (X : MP) (N : Nat) :
    ZNG G h H β (mpMul (mpC a) X) N = ratR.mul a (ZNG G h H β X N) := by
  unfold ZNG
  rw [WilsonMatch.sumTo_sumR, WilsonMatch.sumTo_sumR, ← sumR_mulL]
  refine ExpProdE.sumR_ext ratR _ _ (fun j => ?_) (N + 1)
  show mulQ _ (integG G h H (mpMul (mpMul (mpC a) X) (mpPow (wilsonSumG G H) j))) =
    ratR.mul a (mulQ _ (integG G h H (mpMul X (mpPow (wilsonSumG G H) j))))
  have pe : PEq (mpMul (mpMul (mpC a) X) (mpPow (wilsonSumG G H) j))
      (mpMul (mpC a) (mpMul X (mpPow (wilsonSumG G H) j))) := fun ρ => by
    rw [evP_mul, evP_mul, evP_mul, evP_mul]
    generalize evP ρ X = x; generalize evP ρ (mpC a) = u; generalize evP ρ (mpPow (wilsonSumG G H) j) = p
    q_ring
  rw [integG_eq, integG_eq, integN_peq G h hh _ _ _ pe, HaarGenE.integN_smul G h]
  generalize integN G h (nLinks H) (mpMul X (mpPow (wilsonSumG G H) j)) = b
  generalize qdiv (qpow β j) (qN (factN j)) = c
  q_ring

end

end ZLin

#print axioms ZLin.sumR_mulL
#print axioms ZLin.zng_add
#print axioms ZLin.zng_smul
