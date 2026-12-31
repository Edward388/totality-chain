/-
  lib/WeierChord.lean — T46 shared library, cycle 781 (G708–G710): chord law for the general Weierstrass form (inverse witness, no integral domain hypothesis).

  E : y² + a₁xy + a₃y = x³ + a₂x² + a₄x + a₆  (onW).
    chord_third   P₀, Q = (x₁, y₀ + l(x₁ − x₀)) on the curve, w(x₁ − x₀) = 1 ⇒ (x', y₀ + l(x' − x₀)) on the curve,  x' = l² + a₁l − a₂ − x₀ − x₁
    neg_on        (x, y) on the curve ⇒ (x, −y − a₁x − a₃) on the curve
    tangent_third, tangent_on   l(2y₀ + a₁x₀ + a₃) = 3x₀² + 2a₂x₀ + a₄ − a₁y₀ ⇒ 2P on the curve
    chord_on      P₀ + Q = (x', −(y₀ + l(x' − x₀)) − a₁x' − a₃) on the curve   (general version of agent1 lang/Z8Chord)
  Proof: adding (X − x₀)(X − x₁)(X − x') to g(X) = E(X, line) gives a linear polynomial with slope A; the certificate
  g(x') = (1 − (x' − x₀)w)·g(x₀) + (x' − x₀)w·g(x₁) − A(x' − x₀)(w(x₁ − x₀) − 1) via lib_lc.
  Lean 4 core only, no axioms.
-/
import lib.DirMobius
import lib.LinComb

namespace LibWeierChord
open DetChain LibRing

variable {R : Type} (K : CRing R) (a1 a2 a3 a4 a6 : R)

def onW (x y : R) : Prop :=
  K.add (K.add (K.mul y y) (K.mul (K.mul a1 x) y)) (K.mul a3 y)
    = K.add (K.add (K.add (K.mul (K.mul x x) x) (K.mul a2 (K.mul x x))) (K.mul a4 x)) a6

/-- **Third intersection point.** -/
theorem chord_third (x0 y0 x1 l w : R) (h0 : onW K a1 a2 a3 a4 a6 x0 y0)
    (h1 : onW K a1 a2 a3 a4 a6 x1 (K.add y0 (K.mul l (K.add x1 (K.neg x0))))) (hw : K.mul w (K.add x1 (K.neg x0)) = K.one) :
    onW K a1 a2 a3 a4 a6 (K.add (K.add (K.add (K.add (K.mul l l) (K.mul a1 l)) (K.neg a2)) (K.neg x0)) (K.neg x1)) (K.add y0 (K.mul l (K.add (K.add (K.add (K.add (K.add (K.mul l l) (K.mul a1 l)) (K.neg a2)) (K.neg x0)) (K.neg x1)) (K.neg x0)))) := by
  unfold onW at h0 h1 ⊢
  lib_lc K [h0, h1, hw] [(K.add K.one (K.neg (K.mul (K.add (K.add (K.add (K.add (K.add (K.mul l l) (K.mul a1 l)) (K.neg a2)) (K.neg x0)) (K.neg x1)) (K.neg x0)) w))), (K.mul (K.add (K.add (K.add (K.add (K.add (K.mul l l) (K.mul a1 l)) (K.neg a2)) (K.neg x0)) (K.neg x1)) (K.neg x0)) w), (K.neg (K.mul (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (K.mul (K.add K.one K.one) l) (K.add y0 (K.neg (K.mul l x0)))) (K.mul a1 (K.add y0 (K.neg (K.mul l x0))))) (K.mul a3 l)) (K.neg a4)) (K.mul x0 x1)) (K.mul x0 (K.add (K.add (K.add (K.add (K.mul l l) (K.mul a1 l)) (K.neg a2)) (K.neg x0)) (K.neg x1)))) (K.mul x1 (K.add (K.add (K.add (K.add (K.mul l l) (K.mul a1 l)) (K.neg a2)) (K.neg x0)) (K.neg x1)))) (K.add (K.add (K.add (K.add (K.add (K.mul l l) (K.mul a1 l)) (K.neg a2)) (K.neg x0)) (K.neg x1)) (K.neg x0))))]

/-- **Negation.** -/
theorem neg_on (x y : R) (h : onW K a1 a2 a3 a4 a6 x y) :
    onW K a1 a2 a3 a4 a6 x (K.add (K.add (K.neg y) (K.neg (K.mul a1 x))) (K.neg a3)) := by
  unfold onW at h ⊢
  lib_lc K [h] [K.one]

/-- **Chord law: P₀ + Q is on the curve.** -/
theorem chord_on (x0 y0 x1 l w : R) (h0 : onW K a1 a2 a3 a4 a6 x0 y0)
    (h1 : onW K a1 a2 a3 a4 a6 x1 (K.add y0 (K.mul l (K.add x1 (K.neg x0))))) (hw : K.mul w (K.add x1 (K.neg x0)) = K.one) :
    onW K a1 a2 a3 a4 a6 (K.add (K.add (K.add (K.add (K.mul l l) (K.mul a1 l)) (K.neg a2)) (K.neg x0)) (K.neg x1))
      (K.add (K.add (K.neg (K.add y0 (K.mul l (K.add (K.add (K.add (K.add (K.add (K.mul l l) (K.mul a1 l)) (K.neg a2)) (K.neg x0)) (K.neg x1)) (K.neg x0))))) (K.neg (K.mul a1 (K.add (K.add (K.add (K.add (K.mul l l) (K.mul a1 l)) (K.neg a2)) (K.neg x0)) (K.neg x1))))) (K.neg a3)) :=
  neg_on K a1 a2 a3 a4 a6 _ _ (chord_third K a1 a2 a3 a4 a6 x0 y0 x1 l w h0 h1 hw)

/-- **Tangent law: third intersection point (the negative of 2P).** l(2y₀ + a₁x₀ + a₃) = 3x₀² + 2a₂x₀ + a₄ − a₁y₀. -/
theorem tangent_third (x0 y0 l : R) (h0 : onW K a1 a2 a3 a4 a6 x0 y0)
    (ht : (K.mul l (K.add (K.add (K.mul (K.add K.one K.one) y0) (K.mul a1 x0)) a3)) = (K.add (K.add (K.add (K.mul (K.mul (K.add (K.add K.one K.one) K.one) x0) x0) (K.mul (K.mul (K.add K.one K.one) a2) x0)) a4) (K.neg (K.mul a1 y0)))) :
    onW K a1 a2 a3 a4 a6 (K.add (K.add (K.add (K.mul l l) (K.mul a1 l)) (K.neg a2)) (K.neg (K.mul (K.add K.one K.one) x0))) (K.add y0 (K.mul l (K.add (K.add (K.add (K.add (K.mul l l) (K.mul a1 l)) (K.neg a2)) (K.neg (K.mul (K.add K.one K.one) x0))) (K.neg x0)))) := by
  unfold onW at h0 ⊢
  lib_lc K [h0, ht] [K.one, (K.add (K.add (K.add (K.add (K.mul l l) (K.mul a1 l)) (K.neg a2)) (K.neg (K.mul (K.add K.one K.one) x0))) (K.neg x0))]

/-- **Tangent law: 2P is on the curve.** -/
theorem tangent_on (x0 y0 l : R) (h0 : onW K a1 a2 a3 a4 a6 x0 y0)
    (ht : (K.mul l (K.add (K.add (K.mul (K.add K.one K.one) y0) (K.mul a1 x0)) a3)) = (K.add (K.add (K.add (K.mul (K.mul (K.add (K.add K.one K.one) K.one) x0) x0) (K.mul (K.mul (K.add K.one K.one) a2) x0)) a4) (K.neg (K.mul a1 y0)))) :
    onW K a1 a2 a3 a4 a6 (K.add (K.add (K.add (K.mul l l) (K.mul a1 l)) (K.neg a2)) (K.neg (K.mul (K.add K.one K.one) x0))) (K.add (K.add (K.neg (K.add y0 (K.mul l (K.add (K.add (K.add (K.add (K.mul l l) (K.mul a1 l)) (K.neg a2)) (K.neg (K.mul (K.add K.one K.one) x0))) (K.neg x0))))) (K.neg (K.mul a1 (K.add (K.add (K.add (K.mul l l) (K.mul a1 l)) (K.neg a2)) (K.neg (K.mul (K.add K.one K.one) x0)))))) (K.neg a3)) :=
  neg_on K a1 a2 a3 a4 a6 _ _ (tangent_third K a1 a2 a3 a4 a6 x0 y0 l h0 ht)

end LibWeierChord

#print axioms LibWeierChord.chord_third
#print axioms LibWeierChord.chord_on
#print axioms LibWeierChord.tangent_on

#print axioms LibWeierChord.neg_on
#print axioms LibWeierChord.tangent_third
