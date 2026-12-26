/-
  lang/KumQuad — LGL Shimura step, piece E10 (the Kummer quadratic). For P, Q on y^2 = f(x) with d (x_1 − x_2) = 1,
  both X = x(P + Q) and X = x(P − Q) are roots of the quadratic, with coefficients in x_1, x_2 only (lang/ChordKummer),
      (x_1 − x_2)^2 X^2 − 2 C X + B = 0                                                     (quad_S, quad_D)
  so x(P + Q) is determined by x(P), x(Q) up to the choice of a root (the sign of y(Q)): the biquadratic relation behind the
  x-only route to associativity.
    vieta, quad_S, quad_D
  Lean 4 core plus lang/ChordKummer; proofs by hand (lib_ring), no axioms.
-/
import lang.ChordKummer

namespace KumQuad

open DetChain LibRing ChordThird ChordPoint ChordKummer

section
variable {R : Type} (K : CRing R)

/-- a root of X^2 − σ X + π for σ = X + X', π = X X'. -/
theorem vieta (X X' : R) : K.add (K.add (K.mul X X) (K.neg (K.mul (K.add X X') X))) (K.mul X X') = K.zero := by
  lib_ring

theorem quad_S (a2 a4 a6 x1 y1 x2 y2 d : R) (h1 : K.mul y1 y1 = fW K a2 a4 a6 x1) (h2 : K.mul y2 y2 = fW K a2 a4 a6 x2)
    (hd : K.mul d (K.add x1 (K.neg x2)) = K.one) :
    K.add (K.add (K.mul (K.mul (K.add x1 (K.neg x2)) (K.add x1 (K.neg x2))) (K.mul (x3 K (pp K a2 (slope K y1 y2 d)) x1 x2) (x3 K (pp K a2 (slope K y1 y2 d)) x1 x2))) (K.neg (K.mul (K.mul (K.add K.one K.one) (kC K a2 a4 a6 x1 x2)) (x3 K (pp K a2 (slope K y1 y2 d)) x1 x2)))) (kB K a2 a4 a6 x1 x2) = K.zero := by
  have v := vieta K (x3 K (pp K a2 (slope K y1 y2 d)) x1 x2) (x3 K (pp K a2 (slope K y1 (K.neg y2) d)) x1 x2)
  rw [kum_sum K a2 a4 a6 x1 y1 x2 y2 d h1 h2 hd, kum_prod K a2 a4 a6 x1 y1 x2 y2 d h1 h2 hd] at v
  have e : K.add (K.add (K.mul (K.mul (K.add x1 (K.neg x2)) (K.add x1 (K.neg x2))) (K.mul (x3 K (pp K a2 (slope K y1 y2 d)) x1 x2) (x3 K (pp K a2 (slope K y1 y2 d)) x1 x2))) (K.neg (K.mul (K.mul (K.add K.one K.one) (kC K a2 a4 a6 x1 x2)) (x3 K (pp K a2 (slope K y1 y2 d)) x1 x2)))) (kB K a2 a4 a6 x1 x2)
      = K.add (K.mul (K.mul (K.add x1 (K.neg x2)) (K.add x1 (K.neg x2))) (K.add (K.add (K.mul (x3 K (pp K a2 (slope K y1 y2 d)) x1 x2) (x3 K (pp K a2 (slope K y1 y2 d)) x1 x2))
            (K.neg (K.mul (K.mul (K.add K.one K.one) (K.mul (K.mul d d) (kC K a2 a4 a6 x1 x2))) (x3 K (pp K a2 (slope K y1 y2 d)) x1 x2))))
            (K.mul (K.mul d d) (kB K a2 a4 a6 x1 x2))))
          (K.mul (K.add (K.mul d (K.add x1 (K.neg x2))) (K.neg K.one)) (K.mul (K.add (K.mul d (K.add x1 (K.neg x2))) K.one)
            (K.add (K.mul (K.mul (K.add K.one K.one) (kC K a2 a4 a6 x1 x2)) (x3 K (pp K a2 (slope K y1 y2 d)) x1 x2)) (K.neg (kB K a2 a4 a6 x1 x2))))) := by
    lib_ring
  rw [e, v, hd]
  lib_ring

theorem quad_D (a2 a4 a6 x1 y1 x2 y2 d : R) (h1 : K.mul y1 y1 = fW K a2 a4 a6 x1) (h2 : K.mul y2 y2 = fW K a2 a4 a6 x2)
    (hd : K.mul d (K.add x1 (K.neg x2)) = K.one) :
    K.add (K.add (K.mul (K.mul (K.add x1 (K.neg x2)) (K.add x1 (K.neg x2))) (K.mul (x3 K (pp K a2 (slope K y1 (K.neg y2) d)) x1 x2) (x3 K (pp K a2 (slope K y1 (K.neg y2) d)) x1 x2))) (K.neg (K.mul (K.mul (K.add K.one K.one) (kC K a2 a4 a6 x1 x2)) (x3 K (pp K a2 (slope K y1 (K.neg y2) d)) x1 x2)))) (kB K a2 a4 a6 x1 x2) = K.zero := by
  have v := vieta K (x3 K (pp K a2 (slope K y1 (K.neg y2) d)) x1 x2) (x3 K (pp K a2 (slope K y1 y2 d)) x1 x2)
  have hs : K.add (x3 K (pp K a2 (slope K y1 (K.neg y2) d)) x1 x2) (x3 K (pp K a2 (slope K y1 y2 d)) x1 x2) = K.add (x3 K (pp K a2 (slope K y1 y2 d)) x1 x2) (x3 K (pp K a2 (slope K y1 (K.neg y2) d)) x1 x2) := K.add_comm _ _
  have hp : K.mul (x3 K (pp K a2 (slope K y1 (K.neg y2) d)) x1 x2) (x3 K (pp K a2 (slope K y1 y2 d)) x1 x2) = K.mul (x3 K (pp K a2 (slope K y1 y2 d)) x1 x2) (x3 K (pp K a2 (slope K y1 (K.neg y2) d)) x1 x2) := K.mul_comm _ _
  rw [hs, hp, kum_sum K a2 a4 a6 x1 y1 x2 y2 d h1 h2 hd, kum_prod K a2 a4 a6 x1 y1 x2 y2 d h1 h2 hd] at v
  have e : K.add (K.add (K.mul (K.mul (K.add x1 (K.neg x2)) (K.add x1 (K.neg x2))) (K.mul (x3 K (pp K a2 (slope K y1 (K.neg y2) d)) x1 x2) (x3 K (pp K a2 (slope K y1 (K.neg y2) d)) x1 x2))) (K.neg (K.mul (K.mul (K.add K.one K.one) (kC K a2 a4 a6 x1 x2)) (x3 K (pp K a2 (slope K y1 (K.neg y2) d)) x1 x2)))) (kB K a2 a4 a6 x1 x2)
      = K.add (K.mul (K.mul (K.add x1 (K.neg x2)) (K.add x1 (K.neg x2))) (K.add (K.add (K.mul (x3 K (pp K a2 (slope K y1 (K.neg y2) d)) x1 x2) (x3 K (pp K a2 (slope K y1 (K.neg y2) d)) x1 x2))
            (K.neg (K.mul (K.mul (K.add K.one K.one) (K.mul (K.mul d d) (kC K a2 a4 a6 x1 x2))) (x3 K (pp K a2 (slope K y1 (K.neg y2) d)) x1 x2))))
            (K.mul (K.mul d d) (kB K a2 a4 a6 x1 x2))))
          (K.mul (K.add (K.mul d (K.add x1 (K.neg x2))) (K.neg K.one)) (K.mul (K.add (K.mul d (K.add x1 (K.neg x2))) K.one)
            (K.add (K.mul (K.mul (K.add K.one K.one) (kC K a2 a4 a6 x1 x2)) (x3 K (pp K a2 (slope K y1 (K.neg y2) d)) x1 x2)) (K.neg (kB K a2 a4 a6 x1 x2))))) := by
    lib_ring
  rw [e, v, hd]
  lib_ring

end

end KumQuad

#print axioms KumQuad.vieta
#print axioms KumQuad.quad_S
#print axioms KumQuad.quad_D
