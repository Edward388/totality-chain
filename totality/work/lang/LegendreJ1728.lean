/-
  lang/LegendreJ1728 — LGL Shimura step, piece E10 (the elliptic points of the level-2 cover X(2) → X(1)). With
  Q = λ^2 − λ + 1, Dj = λ^2 (λ − 1)^2 and P = (λ + 1)(λ − 2)(2λ − 1):
      4 Q^3 − 27 Dj = P^2                                                       (core)
      Nj − 1728 Dj = 64 P^2,  i.e. j − 1728 = 64 P^2 / Dj                        (j_sub)
  so above j = 1728 (the curve with CM by i) the cover is ramified of index 2 at λ = −1, 2, 1/2, and above j = 0
  (CM by a cube root of unity) of index 3 at the roots of Q; the S_3 action permutes {−1, 2, 1/2}:
      P(1 − λ) = −P(λ)                                                          (p_flip)
    two, three, c64, P, core, c256_eq, j_sub, p_flip
  Lean 4 core plus lang/LegendreJ; proofs by hand (lib_ring), no axioms.
-/
import lang.LegendreJ

namespace LegendreJ1728

open DetChain LibRing LegendreJ

section
variable {R : Type} (K : CRing R)

def two : R := K.add K.one K.one
def three : R := K.add (two K) K.one
/-- 64 = 2^6. -/
def c64 : R := K.mul (K.mul (two K) (two K)) (K.mul (K.mul (two K) (two K)) (K.mul (two K) (two K)))

/-- P = (λ + 1)(λ − 2)(2λ − 1). -/
def P (l : R) : R := K.mul (K.mul (K.add l K.one) (K.add l (K.neg (two K)))) (K.add (K.mul (two K) l) (K.neg K.one))

/-- **4 Q^3 − 27 Dj = P^2.** -/
theorem core (l : R) :
    K.add (K.mul (K.mul (two K) (two K)) (K.mul (Q K l) (K.mul (Q K l) (Q K l))))
      (K.neg (K.mul (K.mul (three K) (K.mul (three K) (three K))) (Dj K l))) = K.mul (P K l) (P K l) := by
  show K.add (K.mul (K.mul (K.add K.one K.one) (K.add K.one K.one))
        (K.mul (K.add (K.add (K.mul l l) (K.neg l)) K.one)
          (K.mul (K.add (K.add (K.mul l l) (K.neg l)) K.one) (K.add (K.add (K.mul l l) (K.neg l)) K.one))))
      (K.neg (K.mul (K.mul (K.add (K.add K.one K.one) K.one)
          (K.mul (K.add (K.add K.one K.one) K.one) (K.add (K.add K.one K.one) K.one)))
        (K.mul (K.mul l l) (K.mul (K.add l (K.neg K.one)) (K.add l (K.neg K.one))))))
    = K.mul (K.mul (K.mul (K.add l K.one) (K.add l (K.neg (K.add K.one K.one))))
          (K.add (K.mul (K.add K.one K.one) l) (K.neg K.one)))
        (K.mul (K.mul (K.add l K.one) (K.add l (K.neg (K.add K.one K.one))))
          (K.add (K.mul (K.add K.one K.one) l) (K.neg K.one)))
  lib_ring

theorem c256_eq : c256 K = K.mul (c64 K) (K.mul (two K) (two K)) := by
  show K.mul (K.mul (K.mul (K.add K.one K.one) (K.add K.one K.one)) (K.mul (K.add K.one K.one) (K.add K.one K.one)))
      (K.mul (K.mul (K.add K.one K.one) (K.add K.one K.one)) (K.mul (K.add K.one K.one) (K.add K.one K.one)))
    = K.mul (K.mul (K.mul (K.add K.one K.one) (K.add K.one K.one))
        (K.mul (K.mul (K.add K.one K.one) (K.add K.one K.one)) (K.mul (K.add K.one K.one) (K.add K.one K.one))))
      (K.mul (K.add K.one K.one) (K.add K.one K.one))
  lib_ring

/-- **Nj − 1728 Dj = 64 P^2** (1728 = 64 · 27). -/
theorem j_sub (l : R) :
    K.add (Nj K l) (K.neg (K.mul (K.mul (c64 K) (K.mul (three K) (K.mul (three K) (three K)))) (Dj K l)))
      = K.mul (c64 K) (K.mul (P K l) (P K l)) := by
  rw [← core K l]
  show K.add (K.mul (c256 K) (K.mul (Q K l) (K.mul (Q K l) (Q K l))))
      (K.neg (K.mul (K.mul (c64 K) (K.mul (three K) (K.mul (three K) (three K)))) (Dj K l)))
    = K.mul (c64 K) (K.add (K.mul (K.mul (two K) (two K)) (K.mul (Q K l) (K.mul (Q K l) (Q K l))))
      (K.neg (K.mul (K.mul (three K) (K.mul (three K) (three K))) (Dj K l))))
  rw [c256_eq K]
  lib_ring

/-- **P(1 − λ) = −P(λ).** -/
theorem p_flip (l : R) : P K (K.add K.one (K.neg l)) = K.neg (P K l) := by
  show K.mul (K.mul (K.add (K.add K.one (K.neg l)) K.one) (K.add (K.add K.one (K.neg l)) (K.neg (K.add K.one K.one))))
      (K.add (K.mul (K.add K.one K.one) (K.add K.one (K.neg l))) (K.neg K.one))
    = K.neg (K.mul (K.mul (K.add l K.one) (K.add l (K.neg (K.add K.one K.one))))
      (K.add (K.mul (K.add K.one K.one) l) (K.neg K.one)))
  lib_ring

end

end LegendreJ1728

#print axioms LegendreJ1728.two
#print axioms LegendreJ1728.three
#print axioms LegendreJ1728.c64
#print axioms LegendreJ1728.P
#print axioms LegendreJ1728.core
#print axioms LegendreJ1728.c256_eq
#print axioms LegendreJ1728.j_sub
#print axioms LegendreJ1728.p_flip
