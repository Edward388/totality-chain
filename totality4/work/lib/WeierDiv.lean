/-
  lib/WeierDiv.lean — T46 shared library, cycle 810 (G761–G763): division polynomial ψ₃ and the duplication formula (general Weierstrass form, without division).

  P = (x₀, y₀) ∈ E, η = 2y₀ + a₁x₀ + a₃, N = 3x₀² + 2a₂x₀ + a₄ − a₁y₀ (tangent slope l satisfies lη = N).
    psi3          ψ₃(x) = 3x⁴ + b₂x³ + 3b₄x² + 3b₆x + b₈
    psi3_rel      N² + a₁Nη − (a₂ + 3x₀)η² = −ψ₃(x₀)        (−(b₂ + 12x₀) times the curve difference)
    dup_rel       N² + a₁Nη − (a₂ + 2x₀)η² = x₀⁴ − b₄x₀² − 2b₆x₀ − b₈   (x(2P)·η², −(b₂ + 8x₀) times the curve difference)
    three_tors    if lη = N then (l² + a₁l − a₂ − 2x₀ − x₀)·η² = −ψ₃(x₀): the third x of the tangent is x₀ ⇔ (η invertible) ψ₃(x₀) = 0
  Lean 4 core only, no axioms.
-/
import lib.WeierShortForm

namespace LibWeierDiv
open DetChain LibRing LibWeierChord LibWeierInv

variable {R : Type} (K : CRing R) (a1 a2 a3 a4 a6 : R)

def psi3 (x : R) : R :=
  K.add (K.add (K.add (K.add (K.mul (castN K 3) (K.mul (K.mul x x) (K.mul x x))) (K.mul (B2 K a1 a2) (K.mul (K.mul x x) x)))
    (K.mul (castN K 3) (K.mul (B4 K a1 a3 a4) (K.mul x x)))) (K.mul (castN K 3) (K.mul (B6 K a3 a6) x))) (B8 K a1 a2 a3 a4 a6)

def eta (x y : R) : R := K.add (K.add (K.mul (castN K 2) y) (K.mul a1 x)) a3
def Nn (x y : R) : R := K.add (K.add (K.add (K.mul (castN K 3) (K.mul x x)) (K.mul (castN K 2) (K.mul a2 x))) a4) (K.neg (K.mul a1 y))

def Ediff (x y : R) : R := sub K (K.add (K.add (K.mul y y) (K.mul (K.mul a1 x) y)) (K.mul a3 y))
  (K.add (K.add (K.add (K.mul (K.mul x x) x) (K.mul a2 (K.mul x x))) (K.mul a4 x)) a6)

theorem psi3_key (x y : R) :
    sub K (K.add (K.add (K.mul (Nn K a1 a2 a4 x y) (Nn K a1 a2 a4 x y)) (K.mul a1 (K.mul (Nn K a1 a2 a4 x y) (eta K a1 a3 x y))))
        (K.neg (K.mul (K.add a2 (K.mul (castN K 3) x)) (K.mul (eta K a1 a3 x y) (eta K a1 a3 x y)))))
      (K.neg (psi3 K a1 a2 a3 a4 a6 x))
      = K.mul (K.neg (K.add (B2 K a1 a2) (K.mul (castN K 12) x))) (Ediff K a1 a2 a3 a4 a6 x y) := by
  unfold Nn eta psi3 Ediff B2 B4 B6 B8; lib_ringz

/-- **ψ₃ relation.** -/
theorem psi3_rel (x y : R) (h : onW K a1 a2 a3 a4 a6 x y) :
    K.add (K.add (K.mul (Nn K a1 a2 a4 x y) (Nn K a1 a2 a4 x y)) (K.mul a1 (K.mul (Nn K a1 a2 a4 x y) (eta K a1 a3 x y))))
        (K.neg (K.mul (K.add a2 (K.mul (castN K 3) x)) (K.mul (eta K a1 a3 x y) (eta K a1 a3 x y))))
      = K.neg (psi3 K a1 a2 a3 a4 a6 x) := by
  refine LibLC.close K _ _ _ (psi3_key K a1 a2 a3 a4 a6 x y) ?_
  have : Ediff K a1 a2 a3 a4 a6 x y = K.zero := LibLC.sub_zero_of K h
  rw [this]; lib_ring

theorem dup_key (x y : R) :
    sub K (K.add (K.add (K.mul (Nn K a1 a2 a4 x y) (Nn K a1 a2 a4 x y)) (K.mul a1 (K.mul (Nn K a1 a2 a4 x y) (eta K a1 a3 x y))))
        (K.neg (K.mul (K.add a2 (K.mul (castN K 2) x)) (K.mul (eta K a1 a3 x y) (eta K a1 a3 x y)))))
      (K.add (K.add (K.add (K.mul (K.mul x x) (K.mul x x)) (K.neg (K.mul (B4 K a1 a3 a4) (K.mul x x))))
        (K.neg (K.mul (castN K 2) (K.mul (B6 K a3 a6) x)))) (K.neg (B8 K a1 a2 a3 a4 a6)))
      = K.mul (K.neg (K.add (B2 K a1 a2) (K.mul (castN K 8) x))) (Ediff K a1 a2 a3 a4 a6 x y) := by
  unfold Nn eta Ediff B2 B4 B6 B8; lib_ringz

/-- **Duplication formula: x(2P)·η² = x⁴ − b₄x² − 2b₆x − b₈.** -/
theorem dup_rel (x y : R) (h : onW K a1 a2 a3 a4 a6 x y) :
    K.add (K.add (K.mul (Nn K a1 a2 a4 x y) (Nn K a1 a2 a4 x y)) (K.mul a1 (K.mul (Nn K a1 a2 a4 x y) (eta K a1 a3 x y))))
        (K.neg (K.mul (K.add a2 (K.mul (castN K 2) x)) (K.mul (eta K a1 a3 x y) (eta K a1 a3 x y))))
      = K.add (K.add (K.add (K.mul (K.mul x x) (K.mul x x)) (K.neg (K.mul (B4 K a1 a3 a4) (K.mul x x))))
        (K.neg (K.mul (castN K 2) (K.mul (B6 K a3 a6) x)))) (K.neg (B8 K a1 a2 a3 a4 a6)) := by
  refine LibLC.close K _ _ _ (dup_key K a1 a2 a3 a4 a6 x y) ?_
  have : Ediff K a1 a2 a3 a4 a6 x y = K.zero := LibLC.sub_zero_of K h
  rw [this]; lib_ring

/-- **3-torsion: if lη = N then (third x of the tangent − x₀)·η² = −ψ₃(x₀).** -/
theorem three_tors (x y l : R) (h : onW K a1 a2 a3 a4 a6 x y) (hl : K.mul l (eta K a1 a3 x y) = Nn K a1 a2 a4 x y) :
    K.mul (K.add (K.add (K.add (K.add (K.mul l l) (K.mul a1 l)) (K.neg a2)) (K.neg x)) (K.neg (K.mul (castN K 2) x)))
        (K.mul (eta K a1 a3 x y) (eta K a1 a3 x y)) = K.neg (psi3 K a1 a2 a3 a4 a6 x) := by
  rw [← psi3_rel K a1 a2 a3 a4 a6 x y h, ← hl]
  generalize eta K a1 a3 x y = e; lib_ring

end LibWeierDiv

#print axioms LibWeierDiv.psi3_rel
#print axioms LibWeierDiv.dup_rel
#print axioms LibWeierDiv.three_tors

#print axioms LibWeierDiv.psi3_key
#print axioms LibWeierDiv.dup_key
