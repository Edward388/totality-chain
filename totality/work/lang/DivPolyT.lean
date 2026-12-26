/-
  lang/DivPolyT — LGL Shimura step, piece E10 (toward assoc_all, step C2 (c): tripling by division polynomials). With
  ψ_3 of lang/DivPolyN and
      q_4 = 2 g'(x) ψ_3 − 16 g(x)^2 = ψ_4 / ψ_2                                                       (q4, q4_explicit)
  (explicitly 2x^6 + 4a_2 x^5 + 10a_4 x^4 + 40a_6 x^3 + 10b_8 x^2 + (b_2b_8 − b_4b_6) x + (b_4b_8 − b_6^2)), for
  P = (x, y) on the curve with e · 2y = 1 and u ψ_3 = 1 the chord through P and 2P has inverse d = u (2y)^2
  (chord_d) and
      x(P + 2P) = x − ψ_2 ψ_4 / ψ_3^2 = x − (2y)^2 q_4 u^2                                         (trip_x)
  The identity is an explicit combination of e · 2y = 1, u ψ_3 = 1, y^2 = g(x) and g'^2 + ψ_3 = 4g(a_2 + 3x)
  (lang/DivPolyN.dg_psi3), checked numerically in work/data/assoc/divpoly.py.
    c16, q4, q4_explicit, yD_eq, chord_d, trip_x
  Lean 4 core plus lang/DivPolyN, lang/TangentCancel; proofs by hand (lib_ring), no axioms.
-/
import lang.DivPolyN
import lang.TangentCancel

namespace DivPolyT

open DetChain LibRing ChordThird ChordPoint ChordRat TangentThird TangentPoint TangentCancel DivPolyN

section
variable {R : Type} (K : CRing R)

def c16 : R := K.mul (c4 K) (c4 K)

/-- q_4 = ψ_4 / ψ_2. -/
def q4 (a2 a4 a6 x : R) : R :=
  K.add (K.mul (K.mul (c2 K) (dg K a2 a4 x)) (psi3 K a2 a4 a6 x))
    (K.neg (K.mul (c16 K) (K.mul (gc K a2 a4 a6 x) (gc K a2 a4 a6 x))))

/-- q_4 written out in x and the coefficients. -/
theorem q4_explicit (a2 a4 a6 x : R) :
    q4 K a2 a4 a6 x = K.add (K.add (K.add (K.add (K.add (K.add
      (K.mul (c2 K) (K.mul (K.mul x x) (K.mul x (K.mul x (K.mul x x)))))
      (K.mul (K.mul (c4 K) a2) (K.mul (K.mul x x) (K.mul x (K.mul x x)))))
      (K.mul (K.mul (K.add (c4 K) (c6 K)) a4) (K.mul (K.mul x x) (K.mul x x))))
      (K.mul (K.mul (K.mul (c4 K) (K.add (c4 K) (c6 K))) a6) (K.mul x (K.mul x x))))
      (K.mul (K.mul (K.add (c4 K) (c6 K)) (K.add (K.mul (c4 K) (K.mul a2 a6)) (K.neg (K.mul a4 a4)))) (K.mul x x)))
      (K.mul (K.add (K.mul (K.mul (c4 K) a2) (K.add (K.mul (c4 K) (K.mul a2 a6)) (K.neg (K.mul a4 a4))))
        (K.neg (K.mul (K.mul (c2 K) a4) (K.mul (c4 K) a6)))) x))
      (K.add (K.mul (K.mul (c2 K) a4) (K.add (K.mul (c4 K) (K.mul a2 a6)) (K.neg (K.mul a4 a4))))
        (K.neg (K.mul (K.mul (c4 K) a6) (K.mul (c4 K) a6)))) := by
  unfold q4 dg psi3 gc c16 c12 c6 c4 c3 c2
  lib_ring

theorem yD_eq (a2 x y m : R) :
    yD K a2 x y m = K.add (K.mul m (K.add x (K.neg (x3t K (pp K a2 m) x)))) (K.neg y) := by
  unfold yD cs
  lib_ring

/-- the chord inverse: d = u (2y)^2. -/
theorem chord_d (d u e y x xD ps : R) (hx : xD = K.add x (K.neg (K.mul ps (K.mul e e))))
    (hd : K.mul d (K.add x (K.neg xD)) = K.one) (hu : K.mul u ps = K.one) (he : K.mul e (K.add y y) = K.one) :
    d = K.mul u (K.mul (K.add y y) (K.add y y)) := by
  have k1 : K.mul (K.mul d (K.add x (K.neg xD))) (K.mul u (K.mul (K.add y y) (K.add y y)))
      = K.mul d (K.mul (K.mul u ps) (K.mul (K.mul e (K.add y y)) (K.mul e (K.add y y)))) := by
    rw [hx]
    lib_ring
  rw [hd, hu, he] at k1
  have k2 : d = K.mul d (K.mul K.one (K.mul K.one K.one)) := by lib_ring
  rw [k2, ← k1]
  lib_ring

/-- **x(3P) = x − (2y)^2 q_4 / ψ_3^2.** -/
theorem trip_x (a2 a4 a6 x y e u d : R) (h1 : K.mul y y = gc K a2 a4 a6 x) (he : K.mul e (K.add y y) = K.one)
    (hu : K.mul u (psi3 K a2 a4 a6 x) = K.one)
    (hd : K.mul d (K.add x (K.neg (x3t K (pp K a2 (tslope K a2 a4 x e)) x))) = K.one) :
    x3 K (pp K a2 (slope K y (yD K a2 x y (tslope K a2 a4 x e)) d)) x (x3t K (pp K a2 (tslope K a2 a4 x e)) x)
      = K.add x (K.neg (K.mul (K.mul (K.add y y) (K.add y y)) (K.mul (q4 K a2 a4 a6 x) (K.mul u u)))) := by
  have hx := dbl_x K a2 a4 a6 x y e h1 he
  rw [yD_eq K a2 x y (tslope K a2 a4 x e)]
  generalize hxD : x3t K (pp K a2 (tslope K a2 a4 x e)) x = xD at hx hd ⊢
  have hdd := chord_d K d u e y x xD (psi3 K a2 a4 a6 x) hx hd hu he
  rw [hdd, hx]
  have hs : slope K y (K.add (K.mul (tslope K a2 a4 x e) (K.add x (K.neg (K.add x (K.neg (K.mul (psi3 K a2 a4 a6 x) (K.mul e e))))))) (K.neg y))
      (K.mul u (K.mul (K.add y y) (K.add y y))) = K.add (K.mul u (K.mul (K.add y y) (K.mul (K.add y y) (K.add y y)))) (K.neg (K.mul (dg K a2 a4 x) e)) := by
    have k : slope K y (K.add (K.mul (tslope K a2 a4 x e) (K.add x (K.neg (K.add x (K.neg (K.mul (psi3 K a2 a4 a6 x) (K.mul e e))))))) (K.neg y))
        (K.mul u (K.mul (K.add y y) (K.add y y)))
        = K.add (K.mul u (K.mul (K.add y y) (K.mul (K.add y y) (K.add y y)))) (K.neg (K.mul (K.mul (dg K a2 a4 x) e)
            (K.mul (K.mul u (psi3 K a2 a4 a6 x)) (K.mul (K.mul e (K.add y y)) (K.mul e (K.add y y)))))) := by
      unfold slope tslope
      lib_ring
    rw [k, hu, he]
    lib_ring
  rw [hs]
  have k : x3 K (pp K a2 (K.add (K.mul u (K.mul (K.add y y) (K.mul (K.add y y) (K.add y y)))) (K.neg (K.mul (dg K a2 a4 x) e)))) x (K.add x (K.neg (K.mul (psi3 K a2 a4 a6 x) (K.mul e e)))) = K.add (K.add x (K.neg (K.mul (K.mul (K.add y y) (K.add y y)) (K.mul (q4 K a2 a4 a6 x) (K.mul u u))))) (K.add (K.add (K.add (K.add (K.add (K.neg (K.mul (K.mul (c2 K) (K.mul u (K.mul (K.add y y) (K.add y y)))) (K.mul (dg K a2 a4 x) (K.add (K.mul e (K.add y y)) (K.neg K.one))))) (K.mul (K.mul (c2 K) (K.mul u (K.mul (K.add y y) (K.add y y)))) (K.mul (dg K a2 a4 x) (K.add (K.mul u (psi3 K a2 a4 a6 x)) (K.neg K.one))))) (K.mul (K.add a2 (K.mul (c3 K) x)) (K.add (K.mul (K.mul e (K.add y y)) (K.mul e (K.add y y))) (K.neg K.one)))) (K.neg (K.mul (K.mul (c4 K) (K.mul e e)) (K.mul (K.add a2 (K.mul (c3 K) x)) (K.add (K.mul y y) (K.neg (gc K a2 a4 a6 x))))))) (K.mul (K.mul (c16 K) (K.mul (K.mul u u) (K.mul (K.add y y) (K.add y y)))) (K.mul (K.add (K.mul y y) (gc K a2 a4 a6 x)) (K.add (K.mul y y) (K.neg (gc K a2 a4 a6 x)))))) (K.mul (K.mul e e) (K.add (K.add (K.mul (dg K a2 a4 x) (dg K a2 a4 x)) (psi3 K a2 a4 a6 x)) (K.neg (K.mul (K.mul (c4 K) (gc K a2 a4 a6 x)) (K.add a2 (K.mul (c3 K) x))))))) := by
    unfold x3 pp q4 c16 c4 c3 c2
    lib_ring
  rw [k, he, hu, h1, dg_psi3 K a2 a4 a6 x]
  lib_ring

end

end DivPolyT

#print axioms DivPolyT.c16
#print axioms DivPolyT.q4
#print axioms DivPolyT.q4_explicit
#print axioms DivPolyT.yD_eq
#print axioms DivPolyT.chord_d
#print axioms DivPolyT.trip_x
