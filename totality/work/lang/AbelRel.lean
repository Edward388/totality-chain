/-
  lang/AbelRel — LGL Shimura step, piece E5 (curve case: the relation (P) + (Q) ∼ (P + Q) + (O)). With the line
  ℓ = y − (m x + c) through P = (x_1, y_1), Q = (x_2, y_2) and third point R = (x_3, m x_3 + c) (lang/AbelLine), the
  vertical line v = x − x_3 through R and P + Q = −R has norm v^2, and
      N(ℓ) · (x − x_3) = −(x − x_1)(x − x_2) · N(v)                                          (rel_norm)
  so f = ℓ / v has divisor (P) + (Q) − (P + Q) − (O). The line vanishes at R (ln_third) and takes the value
  −2 y_R at P + Q = (x_3, −y_R) (ln_sum), so the zero of v at P + Q is a pole of f exactly when 2 y_R ≠ 0.
    vn, vnorm, rel_norm, ln_third, ln_sum
  Lean 4 core plus lang/AbelLine; proofs by hand (lib_ring), no axioms.
-/
import lang.AbelLine

namespace AbelRel

open DetChain LibRing ChordThird ChordPoint AbelLine

section
variable {R : Type} (K : CRing R)

/-- the vertical line v = x − x_3. -/
def vn (x3v x : R) : R := K.add x (K.neg x3v)

/-- N(v) = v^2 (v does not involve y). -/
theorem vnorm (x3v x : R) : K.mul (vn K x3v x) (vn K x3v x) = K.mul (K.add x (K.neg x3v)) (K.add x (K.neg x3v)) := rfl

/-- **N(ℓ) · v = −(x − x_1)(x − x_2) · N(v).** -/
theorem rel_norm (a2 a4 a6 m c x y x1 x2 d : R) (hy : K.mul y y = fW K a2 a4 a6 x)
    (h1 : gc K (pp K a2 m) (qq K a4 m c) (rr K a6 c) x1 = K.zero) (h2 : gc K (pp K a2 m) (qq K a4 m c) (rr K a6 c) x2 = K.zero) (hd : K.mul d (K.add x1 (K.neg x2)) = K.one) :
    K.mul (K.mul (ln K m c x y) (ln K m c x (K.neg y))) (vn K (x3 K (pp K a2 m) x1 x2) x)
      = K.neg (K.mul (K.mul (K.add x (K.neg x1)) (K.add x (K.neg x2))) (K.mul (vn K (x3 K (pp K a2 m) x1 x2) x) (vn K (x3 K (pp K a2 m) x1 x2) x))) := by
  rw [lnorm3 K a2 a4 a6 m c x y x1 x2 d hy h1 h2 hd]
  unfold vn
  lib_ring

/-- ℓ vanishes at R = (x_3, m x_3 + c). -/
theorem ln_third (m c x3v : R) : ln K m c x3v (K.add (K.mul m x3v) c) = K.zero := by
  unfold ln
  lib_ring

/-- ℓ(P + Q) = −2 y_R. -/
theorem ln_sum (m c x3v : R) :
    ln K m c x3v (K.neg (K.add (K.mul m x3v) c)) = K.neg (K.add (K.add (K.mul m x3v) c) (K.add (K.mul m x3v) c)) := by
  unfold ln
  lib_ring

end

end AbelRel

#print axioms AbelRel.vn
#print axioms AbelRel.vnorm
#print axioms AbelRel.rel_norm
#print axioms AbelRel.ln_third
#print axioms AbelRel.ln_sum
