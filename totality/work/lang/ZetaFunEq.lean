/-
  lang/ZetaFunEq — LGL Shimura step, piece E9 (the functional equation of the zeta function of a genus one curve).
  With P(T) = 1 − aT + qT² = det (I − T F) (charP, by lang/FrobHasse.det_lin with tr F = a, det F = q) and
  D(T) = (1 − T)(1 − qT), and U = 1/(qT) (written q T U = 1, no division):
      q T² P(U) = P(T)                                                       (num_fe)
      q T² D(U) = D(T)                                                       (den_fe)
      P(U) D(T) = P(T) D(U),  i.e.  Z(1/(qT)) = Z(T) for Z = P/D             (zeta_fe)
  the functional equation Z(1/(qT)) = q^(1−g) T^(2−2g) Z(T) for g = 1, the Poincaré-duality shadow of
  lang/WeilPairDet (det F = q) on the rational zeta function of lang/ZetaDiv.
    P1, D1, charP, num_fe, den_fe, zeta_fe
  Lean 4 core plus lang/FrobHasse; proofs by hand (lib_ring), no axioms.
-/
import lang.FrobHasse

namespace ZetaFunEq

open DetChain LibRing FrobTrace2 FrobHasse

section
variable {R : Type} (K : CRing R)

/-- P(T) = 1 − aT + qT². -/
def P1 (a q T : R) : R := K.add (K.add K.one (K.neg (K.mul a T))) (K.mul q (K.mul T T))

/-- D(T) = (1 − T)(1 − qT). -/
def D1 (q T : R) : R := K.mul (K.add K.one (K.neg T)) (K.add K.one (K.neg (K.mul q T)))

/-- **det (I − T F) = P(T).** -/
theorem charP (M : M2 R) (a q : R) (ha : tr K M = a) (hq : det K M = q) (T : R) :
    det K (lin2 K K.one T M) = P1 K a q T := by
  rw [det_lin K K.one T M, ha, hq]
  show K.add (K.add (K.mul K.one K.one) (K.neg (K.mul (K.mul K.one T) a))) (K.mul (K.mul T T) q)
    = K.add (K.add K.one (K.neg (K.mul a T))) (K.mul q (K.mul T T))
  lib_ring

/-- **q T² P(U) = P(T) when q T U = 1.** -/
theorem num_fe (a q T U : R) (h : K.mul (K.mul q T) U = K.one) :
    K.mul (K.mul q (K.mul T T)) (P1 K a q U) = P1 K a q T := by
  show K.mul (K.mul q (K.mul T T)) (K.add (K.add K.one (K.neg (K.mul a U))) (K.mul q (K.mul U U)))
    = K.add (K.add K.one (K.neg (K.mul a T))) (K.mul q (K.mul T T))
  have e : K.mul (K.mul q (K.mul T T)) (K.add (K.add K.one (K.neg (K.mul a U))) (K.mul q (K.mul U U)))
      = K.add (K.add (K.mul q (K.mul T T)) (K.neg (K.mul (K.mul a T) (K.mul (K.mul q T) U))))
          (K.mul (K.mul (K.mul q T) U) (K.mul (K.mul q T) U)) := by lib_ring
  rw [e, h]
  lib_ring

/-- **q T² D(U) = D(T) when q T U = 1.** -/
theorem den_fe (q T U : R) (h : K.mul (K.mul q T) U = K.one) :
    K.mul (K.mul q (K.mul T T)) (D1 K q U) = D1 K q T := by
  show K.mul (K.mul q (K.mul T T)) (K.mul (K.add K.one (K.neg U)) (K.add K.one (K.neg (K.mul q U))))
    = K.mul (K.add K.one (K.neg T)) (K.add K.one (K.neg (K.mul q T)))
  have e : K.mul (K.mul q (K.mul T T)) (K.mul (K.add K.one (K.neg U)) (K.add K.one (K.neg (K.mul q U))))
      = K.mul (K.add (K.mul q T) (K.neg (K.mul (K.mul q T) U))) (K.add T (K.neg (K.mul (K.mul q T) U))) := by lib_ring
  rw [e, h]
  lib_ring

/-- **P(U) D(T) = P(T) D(U): Z(1/(qT)) = Z(T).** -/
theorem zeta_fe (a q T U : R) (h : K.mul (K.mul q T) U = K.one) :
    K.mul (P1 K a q U) (D1 K q T) = K.mul (P1 K a q T) (D1 K q U) := by
  rw [← num_fe K a q T U h, ← den_fe K q T U h]
  lib_ring

end

end ZetaFunEq

#print axioms ZetaFunEq.P1
#print axioms ZetaFunEq.D1
#print axioms ZetaFunEq.charP
#print axioms ZetaFunEq.num_fe
#print axioms ZetaFunEq.den_fe
#print axioms ZetaFunEq.zeta_fe
