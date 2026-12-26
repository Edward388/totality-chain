/-
  lang/DivPolyN — LGL Shimura step, piece E10 (toward assoc_all, step C2 (c): division polynomials for the positions
  R = 2P and R = 3P of the tangent case). For y^2 = x^3 + a_2 x^2 + a_4 x + a_6 put
      ψ_3 = 3x^4 + 4a_2 x^3 + 6a_4 x^2 + 12a_6 x + (4a_2 a_6 − a_4^2)                              (psi3)
  (the third division polynomial, b_2 = 4a_2, b_4 = 2a_4, b_6 = 4a_6, b_8 = 4a_2 a_6 − a_4^2). Then
      g'(x)^2 + ψ_3 = 4 g(x) (a_2 + 3x)                                                              (dg_psi3)
  and for P = (x, y) on the curve with e · 2y = 1 the doubling has
      x(2P) = x − ψ_1 ψ_3 / ψ_2^2 = x − ψ_3 e^2                                                     (dbl_x)
  the first case of x(nP) = x − ψ_(n−1) ψ_(n+1) / ψ_n^2 (sizes: work/data/assoc/divpoly.py).
    c2, c3, c4, c6, c12, psi3, dg_psi3, dbl_x
  Lean 4 core plus lang/TangentPoint; proofs by hand (lib_ring), no axioms.
-/
import lang.TangentPoint

namespace DivPolyN

open DetChain LibRing ChordThird ChordPoint TangentThird TangentPoint

section
variable {R : Type} (K : CRing R)

def c2 : R := K.add K.one K.one
def c3 : R := K.add (c2 K) K.one
def c4 : R := K.add (c2 K) (c2 K)
def c6 : R := K.add (c3 K) (c3 K)
def c12 : R := K.add (c6 K) (c6 K)

/-- the third division polynomial. -/
def psi3 (a2 a4 a6 x : R) : R :=
  K.add (K.add (K.add (K.add (K.mul (c3 K) (K.mul (K.mul x x) (K.mul x x)))
    (K.mul (K.mul (c4 K) a2) (K.mul x (K.mul x x))))
    (K.mul (K.mul (c6 K) a4) (K.mul x x)))
    (K.mul (K.mul (c12 K) a6) x))
    (K.add (K.mul (c4 K) (K.mul a2 a6)) (K.neg (K.mul a4 a4)))

/-- **g'(x)^2 + ψ_3 = 4 g(x) (a_2 + 3x).** -/
theorem dg_psi3 (a2 a4 a6 x : R) :
    K.add (K.mul (dg K a2 a4 x) (dg K a2 a4 x)) (psi3 K a2 a4 a6 x)
      = K.mul (K.mul (c4 K) (gc K a2 a4 a6 x)) (K.add a2 (K.mul (c3 K) x)) := by
  unfold dg gc psi3 c12 c6 c4 c3 c2
  lib_ring

/-- **x(2P) = x − ψ_3 e^2** when e · 2y = 1. -/
theorem dbl_x (a2 a4 a6 x y e : R) (h1 : K.mul y y = gc K a2 a4 a6 x) (he : K.mul e (K.add y y) = K.one) :
    x3t K (pp K a2 (tslope K a2 a4 x e)) x = K.add x (K.neg (K.mul (psi3 K a2 a4 a6 x) (K.mul e e))) := by
  have k : x3t K (pp K a2 (tslope K a2 a4 x e)) x
      = K.add (K.add x (K.neg (K.mul (psi3 K a2 a4 a6 x) (K.mul e e))))
          (K.add (K.mul (K.add a2 (K.mul (c3 K) x))
              (K.add (K.mul (K.mul e (K.add y y)) (K.mul e (K.add y y))) (K.neg K.one)))
            (K.neg (K.mul (K.mul (K.mul e e) (K.mul (c4 K) (K.add a2 (K.mul (c3 K) x))))
              (K.add (K.mul y y) (K.neg (gc K a2 a4 a6 x)))))) := by
    unfold x3t pp tslope dg gc psi3 c12 c6 c4 c3 c2
    lib_ring
  rw [k, he, h1]
  lib_ring

end

end DivPolyN

#print axioms DivPolyN.c2
#print axioms DivPolyN.c3
#print axioms DivPolyN.c4
#print axioms DivPolyN.c6
#print axioms DivPolyN.c12
#print axioms DivPolyN.psi3
#print axioms DivPolyN.dg_psi3
#print axioms DivPolyN.dbl_x
