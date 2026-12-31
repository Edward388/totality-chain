/-
  lib/WeierDom.lean — T46 shared library, cycle 786 (G718, G720): 2-torsion and the integral-domain version of the chord law (general Weierstrass form).

    two_tors      y = −y − a₁x − a₃ (P = −P) ⇔ η(P) = 2y + a₁x + a₃ = 0;  then 4x³ + b₂x² + 2b₄x + b₆ = 0
    chord_dom     integral domain (NoZD), x₁ ≠ x₀: the third intersection point lies on the curve (without an inverse witness)
    chord_on_dom  P₀ + Q lies on the curve
  Lean 4 core only, no axioms.
-/
import lib.WeierSquare

namespace LibWeierDom
open DetChain LibRing LibWeierChord LibWeierSquare

variable {R : Type} (K : CRing R) (a1 a2 a3 a4 a6 : R)

def ny (x y : R) : R := K.add (K.add (K.neg y) (K.neg (K.mul a1 x))) (K.neg a3)

/-- **P = −P ⇔ η = 0.** -/
theorem two_tors (x y : R) : (y = ny K a1 a3 x y) ↔ eta K a1 a3 x y = K.zero :=
  ⟨fun h => by unfold eta; unfold ny at h; lib_lc K [h] [K.one],
   fun h => by unfold ny; unfold eta at h; lib_lc K [h] [K.one]⟩

theorem two_tors_quartic (x y : R) (hP : onW K a1 a2 a3 a4 a6 x y) (h : y = ny K a1 a3 x y) :
    quartic K a1 a2 a3 a4 a6 x = K.zero := by
  rw [← sq_complete K a1 a2 a3 a4 a6 x y hP, (two_tors K a1 a3 x y).1 h]; lib_ring

/-- **Third intersection point, integral-domain version.** -/
theorem chord_dom (hK : NoZD K) (x0 y0 x1 l : R) (h0 : onW K a1 a2 a3 a4 a6 x0 y0)
    (h1 : onW K a1 a2 a3 a4 a6 x1 (K.add y0 (K.mul l (K.add x1 (K.neg x0))))) (hne : K.add x1 (K.neg x0) ≠ K.zero) :
    onW K a1 a2 a3 a4 a6 (K.add (K.add (K.add (K.add (K.mul l l) (K.mul a1 l)) (K.neg a2)) (K.neg x0)) (K.neg x1)) (K.add y0 (K.mul l (K.add (K.add (K.add (K.add (K.add (K.mul l l) (K.mul a1 l)) (K.neg a2)) (K.neg x0)) (K.neg x1)) (K.neg x0)))) := by
  unfold onW at h0 h1 ⊢
  have hA : K.mul (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (K.mul (K.add K.one K.one) l) (K.add y0 (K.neg (K.mul l x0)))) (K.mul a1 (K.add y0 (K.neg (K.mul l x0))))) (K.mul a3 l)) (K.neg a4)) (K.mul x0 x1)) (K.mul x0 (K.add (K.add (K.add (K.add (K.mul l l) (K.mul a1 l)) (K.neg a2)) (K.neg x0)) (K.neg x1)))) (K.mul x1 (K.add (K.add (K.add (K.add (K.mul l l) (K.mul a1 l)) (K.neg a2)) (K.neg x0)) (K.neg x1)))) (K.add x1 (K.neg x0)) = K.zero := by
    lib_lc K [h1, h0] [K.one, K.neg K.one]
  have hA0 : (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (K.mul (K.add K.one K.one) l) (K.add y0 (K.neg (K.mul l x0)))) (K.mul a1 (K.add y0 (K.neg (K.mul l x0))))) (K.mul a3 l)) (K.neg a4)) (K.mul x0 x1)) (K.mul x0 (K.add (K.add (K.add (K.add (K.mul l l) (K.mul a1 l)) (K.neg a2)) (K.neg x0)) (K.neg x1)))) (K.mul x1 (K.add (K.add (K.add (K.add (K.mul l l) (K.mul a1 l)) (K.neg a2)) (K.neg x0)) (K.neg x1)))) = K.zero := by
    cases hK _ _ hA with
    | inl h => exact h
    | inr h => exact absurd h hne
  lib_lc K [h0, hA0] [K.one, (K.add (K.add (K.add (K.add (K.add (K.mul l l) (K.mul a1 l)) (K.neg a2)) (K.neg x0)) (K.neg x1)) (K.neg x0))]

theorem chord_on_dom (hK : NoZD K) (x0 y0 x1 l : R) (h0 : onW K a1 a2 a3 a4 a6 x0 y0)
    (h1 : onW K a1 a2 a3 a4 a6 x1 (K.add y0 (K.mul l (K.add x1 (K.neg x0))))) (hne : K.add x1 (K.neg x0) ≠ K.zero) :
    onW K a1 a2 a3 a4 a6 (K.add (K.add (K.add (K.add (K.mul l l) (K.mul a1 l)) (K.neg a2)) (K.neg x0)) (K.neg x1)) (ny K a1 a3 (K.add (K.add (K.add (K.add (K.mul l l) (K.mul a1 l)) (K.neg a2)) (K.neg x0)) (K.neg x1)) (K.add y0 (K.mul l (K.add (K.add (K.add (K.add (K.add (K.mul l l) (K.mul a1 l)) (K.neg a2)) (K.neg x0)) (K.neg x1)) (K.neg x0))))) :=
  neg_on K a1 a2 a3 a4 a6 _ _ (chord_dom K a1 a2 a3 a4 a6 hK x0 y0 x1 l h0 h1 hne)

end LibWeierDom

#print axioms LibWeierDom.two_tors
#print axioms LibWeierDom.two_tors_quartic
#print axioms LibWeierDom.chord_on_dom

#print axioms LibWeierDom.chord_dom
