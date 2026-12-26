/-
  lang/LegendreDisc — LGL Shimura step, piece E10 (the Legendre family is the level-2 modular curve away from
  λ = 0, 1). For a Weierstrass curve y^2 = x^3 + a_2 x^2 + a_4 x (a_1 = a_3 = a_6 = 0) the standard invariants are
      b_2 = 4 a_2, b_4 = 2 a_4, b_8 = −a_4^2,  c_4 = b_2^2 − 24 b_4,  Δ = −b_2^2 b_8 − 8 b_4^3.
  For the Legendre curve (a_2 = −(1 + λ), a_4 = λ):
      c_4 = 16 (λ^2 − λ + 1)                                                    (c4_leg)
      Δ = 16 λ^2 (λ − 1)^2                                                      (disc_leg)
      c_4^3 = 16 · Nj(λ),  Δ = 16 · Dj(λ)                                       (c4_cube, disc_dj)
  so j = c_4^3 / Δ is the function Nj / Dj of lang/LegendreJ, and Δ ≠ 0 exactly off λ = 0, 1: the λ-line minus
  {0, 1} is the fine moduli space of elliptic curves with full level-2 structure, mapping to the j-line.
    c4W, discW, c4_leg, disc_leg, c4_cube, disc_dj
  Lean 4 core plus lang/LegendreJ; proofs by hand (lib_ring), no axioms.
-/
import lang.LegendreJ

namespace LegendreDisc

open DetChain LibRing LegendreJ

section
variable {R : Type} (K : CRing R)

/-- c_4 of y^2 = x^3 + a_2 x^2 + a_4 x: (4 a_2)^2 − 24 (2 a_4). -/
def c4W (a2 a4 : R) : R :=
  let two := K.add K.one K.one
  let four := K.mul two two
  let b2 := K.mul four a2
  let b4 := K.mul two a4
  K.add (K.mul b2 b2) (K.neg (K.mul (K.mul (K.mul four (K.add two K.one)) two) b4))

/-- Δ of y^2 = x^3 + a_2 x^2 + a_4 x: −b_2^2 b_8 − 8 b_4^3 with b_8 = −a_4^2. -/
def discW (a2 a4 : R) : R :=
  let two := K.add K.one K.one
  let four := K.mul two two
  let b2 := K.mul four a2
  let b4 := K.mul two a4
  let b8 := K.neg (K.mul a4 a4)
  K.add (K.neg (K.mul (K.mul b2 b2) b8)) (K.neg (K.mul (K.mul four two) (K.mul b4 (K.mul b4 b4))))

theorem c4_leg (l : R) :
    c4W K (K.neg (K.add K.one l)) l
      = K.mul (K.mul (K.mul (K.add K.one K.one) (K.add K.one K.one)) (K.mul (K.add K.one K.one) (K.add K.one K.one))) (Q K l) := by
  show K.add (K.mul (K.mul (K.mul (K.add K.one K.one) (K.add K.one K.one)) (K.neg (K.add K.one l)))
        (K.mul (K.mul (K.add K.one K.one) (K.add K.one K.one)) (K.neg (K.add K.one l))))
      (K.neg (K.mul (K.mul (K.mul (K.mul (K.add K.one K.one) (K.add K.one K.one)) (K.add (K.add K.one K.one) K.one))
        (K.add K.one K.one)) (K.mul (K.add K.one K.one) l)))
    = K.mul (K.mul (K.mul (K.add K.one K.one) (K.add K.one K.one)) (K.mul (K.add K.one K.one) (K.add K.one K.one)))
        (K.add (K.add (K.mul l l) (K.neg l)) K.one)
  lib_ring

theorem disc_leg (l : R) :
    discW K (K.neg (K.add K.one l)) l
      = K.mul (K.mul (K.mul (K.add K.one K.one) (K.add K.one K.one)) (K.mul (K.add K.one K.one) (K.add K.one K.one))) (Dj K l) := by
  show K.add (K.neg (K.mul (K.mul (K.mul (K.mul (K.add K.one K.one) (K.add K.one K.one)) (K.neg (K.add K.one l)))
        (K.mul (K.mul (K.add K.one K.one) (K.add K.one K.one)) (K.neg (K.add K.one l)))) (K.neg (K.mul l l))))
      (K.neg (K.mul (K.mul (K.mul (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one))
        (K.mul (K.mul (K.add K.one K.one) l) (K.mul (K.mul (K.add K.one K.one) l) (K.mul (K.add K.one K.one) l)))))
    = K.mul (K.mul (K.mul (K.add K.one K.one) (K.add K.one K.one)) (K.mul (K.add K.one K.one) (K.add K.one K.one)))
        (K.mul (K.mul l l) (K.mul (K.add l (K.neg K.one)) (K.add l (K.neg K.one))))
  lib_ring

/-- **c_4^3 = 16 Nj(λ).** -/
theorem c4_cube (l : R) :
    K.mul (c4W K (K.neg (K.add K.one l)) l) (K.mul (c4W K (K.neg (K.add K.one l)) l) (c4W K (K.neg (K.add K.one l)) l))
      = K.mul (K.mul (K.mul (K.add K.one K.one) (K.add K.one K.one)) (K.mul (K.add K.one K.one) (K.add K.one K.one))) (Nj K l) := by
  rw [c4_leg K l]
  show K.mul (K.mul (K.mul (K.mul (K.add K.one K.one) (K.add K.one K.one)) (K.mul (K.add K.one K.one) (K.add K.one K.one))) (Q K l))
      (K.mul (K.mul (K.mul (K.mul (K.add K.one K.one) (K.add K.one K.one)) (K.mul (K.add K.one K.one) (K.add K.one K.one))) (Q K l))
        (K.mul (K.mul (K.mul (K.add K.one K.one) (K.add K.one K.one)) (K.mul (K.add K.one K.one) (K.add K.one K.one))) (Q K l)))
    = K.mul (K.mul (K.mul (K.add K.one K.one) (K.add K.one K.one)) (K.mul (K.add K.one K.one) (K.add K.one K.one)))
        (K.mul (K.mul (K.mul (K.mul (K.add K.one K.one) (K.add K.one K.one)) (K.mul (K.add K.one K.one) (K.add K.one K.one)))
          (K.mul (K.mul (K.add K.one K.one) (K.add K.one K.one)) (K.mul (K.add K.one K.one) (K.add K.one K.one))))
          (K.mul (Q K l) (K.mul (Q K l) (Q K l))))
  lib_ring

/-- **Δ = 16 Dj(λ)**, so j = c_4^3 / Δ = Nj / Dj. -/
theorem disc_dj (l : R) :
    discW K (K.neg (K.add K.one l)) l
      = K.mul (K.mul (K.mul (K.add K.one K.one) (K.add K.one K.one)) (K.mul (K.add K.one K.one) (K.add K.one K.one))) (Dj K l) :=
  disc_leg K l

end

end LegendreDisc

#print axioms LegendreDisc.c4W
#print axioms LegendreDisc.discW
#print axioms LegendreDisc.c4_leg
#print axioms LegendreDisc.disc_leg
#print axioms LegendreDisc.c4_cube
#print axioms LegendreDisc.disc_dj
