/-
  lang/CubeCount — T43, cycle 118: the parity of ψ(a) = Σ_x χ(x³ + a) through the number of cube roots of −a.

  For every FF with a primitive cube root of unity w:
    psi_parity    ψ(a) = q − R(a) − 2N(a),  R(a) = #{x : x³ = −a}                (χ = 1 − δ₀ − 2·[χ = −1])
    R_three       −a = x₀³, x₀ ≠ 0 ⇒ R(a) = 3                                    (FinCubic.count_x)
    R_zero        −a not a cube ⇒ R(a) = 0
  So ψ(a) ≡ 1 + R(a) (mod 2): ψ(a) is even exactly when −a is a nonzero cube. Input for the integer finish of the sextic
  Hasse–Davenport (ψ over 𝔽_p and over 𝔽_{p²} have the same parity).

  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import lang.FinCubicNorm

namespace CubeCount

open FTAChain YMChain FiniteRecChain FinField FinConic FinMoment FinCubic LibInt

variable {R : Type} [DecidableEq R] (F : FF R)

def Rc (a : R) : Int := sumK Z (fun x => delta Z (cube F x) (F.K.neg a)) F.els

theorem delta_shift (x a : R) : delta Z (F.K.add (cube F x) a) F.K.zero = delta Z (cube F x) (F.K.neg a) := by
  by_cases h : cube F x = F.K.neg a
  · rw [FinMoment.delta_one _ _ h, FinMoment.delta_one _ _ (by rw [h]; exact DetChain.add_neg' F.K a)]
  · rw [FinMoment.delta_zero _ _ h, FinMoment.delta_zero _ _ (fun e => h (DetChain.neg_unique F.K _ _ e))]

theorem psi_parity (a : R) :
    psi F a = PP F + -1 * Rc F a + -2 * sumK Z (fun x => FinCubicTrace.nq F (F.K.add (cube F x) a)) F.els := by
  show sumK Z (fun x => chi F (F.K.add (cube F x) a)) F.els = _
  have pt : ∀ x, chi F (F.K.add (cube F x) a) = Z.add (Z.add 1 (Z.mul (-1) (delta Z (cube F x) (F.K.neg a))))
      (Z.mul (-2) (FinCubicTrace.nq F (F.K.add (cube F x) a))) := fun x => by
    rw [FinCubicTrace.chi_split F, delta_shift]; rfl
  rw [sumK_ext Z _ _ pt, sumK_add, sumK_add, ← mul_sumK, ← mul_sumK, FinMoment.sum_one F]
  rfl

theorem R_three (w : R) (hw1 : w ≠ F.K.one) (hw3 : cube F w = F.K.one) (a x0 : R) (hx0 : x0 ≠ F.K.zero)
    (h : cube F x0 = F.K.neg a) : Rc F a = 3 := by
  unfold Rc
  rw [← h]
  have := count_x F w hw1 hw3 x0
  rw [FinMoment.delta_zero _ _ hx0] at this
  rw [sumK_ext Z _ _ (fun y => FiniteRecChain.delta_symm Z (cube F y) (cube F x0)), this]
  rfl

theorem R_zero (a : R) (h : ∀ x, cube F x ≠ F.K.neg a) : Rc F a = 0 := by
  unfold Rc
  rw [sumK_ext Z _ (fun _ => (0 : Int)) (fun x => FinMoment.delta_zero _ _ (h x))]
  exact FinMoment.zsum _

end CubeCount

#print axioms CubeCount.delta_shift
#print axioms CubeCount.psi_parity
#print axioms CubeCount.R_three
#print axioms CubeCount.R_zero
