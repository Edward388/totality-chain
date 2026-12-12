/-
  ym/QForm — T45C-g5 step c5: the quadratic form of the reflection pairing.  For observables A, B, a substitution
  s (the reflection θ) and F = xA + yB,
      Z_N(F · F[s]) = x² Z_N(A · A[s]) + xy (Z_N(A · B[s]) + Z_N(B · A[s])) + y² Z_N(B · B[s]),
  for the truncated Wilson integrals of every gauge group with a Haar integral.
    lin2       the observable xA + yB
    peq_quad   F · F[s] ≡ x²(A · A[s]) + xy(A · B[s] + B · A[s]) + y²(B · B[s])
    zng_quad   the expansion of Z_N
  Lean 4 core only, no axioms.
-/
import ym.ZLin

namespace QForm

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem HaarGenP

/-- the observable x A + y B -/
def lin2 (x y : Q) (A B : MP) : MP := mpAdd (mpMul (mpC x) A) (mpMul (mpC y) B)

/-- the expanded form -/
def quad (x y : Q) (A B : MP) (s : Nat → MP) : MP :=
  mpAdd (mpAdd (mpMul (mpC (ratR.mul x x)) (mpMul A (subst s A)))
    (mpMul (mpC (ratR.mul x y)) (mpAdd (mpMul A (subst s B)) (mpMul B (subst s A)))))
    (mpMul (mpC (ratR.mul y y)) (mpMul B (subst s B)))

theorem peq_quad (x y : Q) (A B : MP) (s : Nat → MP) :
    PEq (mpMul (lin2 x y A B) (subst s (lin2 x y A B))) (quad x y A B s) := fun ρ => by
  unfold lin2 quad
  repeat (first | rw [evP_mul] | rw [evP_add] | rw [evP_C] | rw [evP_subst])
  generalize evP ρ A = a; generalize evP ρ B = b
  generalize evP (fun v => evP ρ (s v)) A = a'; generalize evP (fun v => evP ρ (s v)) B = b'
  q_ring

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
/-- **the quadratic form of the pairing** -/
theorem zng_quad (H : Nat) (β : Q) (x y : Q) (A B : MP) (s : Nat → MP) (N : Nat) :
    ZNG G h H β (mpMul (lin2 x y A B) (subst s (lin2 x y A B))) N =
      ratR.add (ratR.add (ratR.mul (ratR.mul x x) (ZNG G h H β (mpMul A (subst s A)) N))
        (ratR.mul (ratR.mul x y) (ratR.add (ZNG G h H β (mpMul A (subst s B)) N) (ZNG G h H β (mpMul B (subst s A)) N))))
        (ratR.mul (ratR.mul y y) (ZNG G h H β (mpMul B (subst s B)) N)) := by
  rw [PlaqShift.zng_peq G h hh H β _ _ (peq_quad x y A B s) N]
  unfold quad
  rw [ZLin.zng_add G h hh, ZLin.zng_add G h hh, ZLin.zng_smul G h hh, ZLin.zng_smul G h hh, ZLin.zng_smul G h hh,
    ZLin.zng_add G h hh]

end

end QForm

#print axioms QForm.peq_quad
#print axioms QForm.zng_quad
