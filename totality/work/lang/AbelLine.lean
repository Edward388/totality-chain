/-
  lang/AbelLine — LGL Shimura step, piece E5 (curve case: Pic^0(E) ≅ E starts with the divisor of a line). For the
  line ℓ = y − (m x + c) on y^2 = f(x) = x^3 + a_2 x^2 + a_4 x + a_6, its norm to k[x] (ℓ times its conjugate under
  y ↦ −y) is
      ℓ(x, y) · ℓ(x, −y) = −g(x),  g = f − (m x + c)^2                                       (lnorm)
  and when the line meets the curve at x_1, x_2 (roots of g, x_1 − x_2 a unit) the norm splits as
      ℓ(x, y) · ℓ(x, −y) = −(x − x_1)(x − x_2)(x − x_3),  x_3 = the third intersection          (lnorm3)
  i.e. div(ℓ) = (P) + (Q) + (R) − 3(O) with P + Q + R = O: the relation (P) + (Q) ∼ (P + Q) + (O) behind the
  isomorphism E → Pic^0(E), P ↦ (P) − (O). The line vanishes at its points (ln_zero).
    ln, ln_zero, lnorm, lnorm3
  Lean 4 core plus lang/ChordPoint; proofs by hand (lib_ring), no axioms.
-/
import lang.ChordPoint

namespace AbelLine

open DetChain LibRing ChordThird ChordPoint

section
variable {R : Type} (K : CRing R)

/-- ℓ(x, y) = y − (m x + c). -/
def ln (m c x y : R) : R := K.add y (K.neg (K.add (K.mul m x) c))

theorem ln_zero (x1 y1 m : R) : ln K m (cs K x1 y1 m) x1 y1 = K.zero := by
  unfold ln cs
  lib_ring

/-- **the norm of ℓ is −g.** -/
theorem lnorm (a2 a4 a6 m c x y : R) (hy : K.mul y y = fW K a2 a4 a6 x) :
    K.mul (ln K m c x y) (ln K m c x (K.neg y)) = K.neg (gc K (pp K a2 m) (qq K a4 m c) (rr K a6 c) x) := by
  rw [g_eq K a2 a4 a6 m c x, ← hy]
  unfold ln
  lib_ring

/-- **div(ℓ) = (P) + (Q) + (R) − 3(O): the norm splits over the three intersections.** -/
theorem lnorm3 (a2 a4 a6 m c x y x1 x2 d : R) (hy : K.mul y y = fW K a2 a4 a6 x)
    (h1 : gc K (pp K a2 m) (qq K a4 m c) (rr K a6 c) x1 = K.zero) (h2 : gc K (pp K a2 m) (qq K a4 m c) (rr K a6 c) x2 = K.zero) (hd : K.mul d (K.add x1 (K.neg x2)) = K.one) :
    K.mul (ln K m c x y) (ln K m c x (K.neg y))
      = K.neg (K.mul (K.mul (K.add x (K.neg x1)) (K.add x (K.neg x2))) (K.add x (K.neg (x3 K (pp K a2 m) x1 x2)))) := by
  rw [lnorm K a2 a4 a6 m c x y hy, split K (pp K a2 m) (qq K a4 m c) (rr K a6 c) x1 x2 x,
    alpha_zero K (pp K a2 m) (qq K a4 m c) (rr K a6 c) x1 x2 d h1 h2 hd, beta_zero K (pp K a2 m) (qq K a4 m c) (rr K a6 c) x1 x2 d h1 h2 hd]
  lib_ring

end

end AbelLine

#print axioms AbelLine.ln
#print axioms AbelLine.ln_zero
#print axioms AbelLine.lnorm
#print axioms AbelLine.lnorm3
