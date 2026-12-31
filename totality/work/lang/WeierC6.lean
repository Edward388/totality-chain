/-
  lang/WeierC6 — LGL Shimura step, piece E10 (the invariant c_6 under changes of coordinates). For
  y^2 = x^3 + a_2 x^2 + a_4 x + a_6 (b_2 = 4 a_2, b_4 = 2 a_4, b_6 = 4 a_6), c_6 = −b_2^3 + 36 b_2 b_4 − 216 b_6
  = 32 (−2 a_2^3 + 9 a_2 a_4 − 27 a_6); with the core p_6 = −2 a_2^3 + 9 a_2 a_4 − 27 a_6 (p6):
      x ↦ x + r  (a_2' = a_2 + 3 r, a_4' = a_4 + 2 a_2 r + 3 r^2, a_6' = a_6 + a_4 r + a_2 r^2 + r^3):   p_6' = p_6   (p6_trans)
      x ↦ u^2 x  (a_2' = u^2 a_2, a_4' = u^4 a_4, a_6' = u^6 a_6):                                 p_6' = u^6 p_6 (p6_scale)
  so c_6 is a modular form of weight 6 on the moduli of Weierstrass curves, next to c_4 (lang/WeierC4, weight 4) and
  Δ (lang/WeierTrans, lang/WeierScale, weight 12).
    p6, tA6, p6_trans, p6_scale
  Lean 4 core plus lang/WeierC4; proofs by hand (lib_ring), no axioms.
-/
import lang.WeierC4

namespace WeierC6

open DetChain LibRing WeierC4

section
variable {R : Type} (K : CRing R)

/-- p_6 = −2 a_2^3 + 9 a_2 a_4 − 27 a_6 (c_6 = 32 p_6). -/
def p6 (a2 a4 a6 : R) : R := K.add (K.add (K.neg (K.mul (K.add K.one K.one) (K.mul a2 (K.mul a2 a2)))) (K.mul (K.mul (K.add (K.add K.one K.one) K.one) (K.add (K.add K.one K.one) K.one)) (K.mul a2 a4))) (K.neg (K.mul (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (K.add (K.add K.one K.one) K.one) (K.add (K.add K.one K.one) K.one))) a6))

def tA6 (r a2 a4 a6 : R) : R := (K.add (K.add (K.add a6 (K.mul a4 r)) (K.mul a2 (K.mul r r))) (K.mul r (K.mul r r)))

/-- **p_6 (hence c_6) is invariant under x ↦ x + r.** -/
theorem p6_trans (r a2 a4 a6 : R) : p6 K (trA2 K r a2) (trA4 K r a2 a4) (tA6 K r a2 a4 a6) = p6 K a2 a4 a6 := by
  show K.add (K.add (K.neg (K.mul (K.add K.one K.one) (K.mul (K.add a2 (K.mul (K.add (K.add K.one K.one) K.one) r)) (K.mul (K.add a2 (K.mul (K.add (K.add K.one K.one) K.one) r)) (K.add a2 (K.mul (K.add (K.add K.one K.one) K.one) r)))))) (K.mul (K.mul (K.add (K.add K.one K.one) K.one) (K.add (K.add K.one K.one) K.one)) (K.mul (K.add a2 (K.mul (K.add (K.add K.one K.one) K.one) r)) (K.add (K.add a4 (K.mul (K.mul (K.add K.one K.one) a2) r)) (K.mul (K.add (K.add K.one K.one) K.one) (K.mul r r)))))) (K.neg (K.mul (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (K.add (K.add K.one K.one) K.one) (K.add (K.add K.one K.one) K.one))) (K.add (K.add (K.add a6 (K.mul a4 r)) (K.mul a2 (K.mul r r))) (K.mul r (K.mul r r))))) = K.add (K.add (K.neg (K.mul (K.add K.one K.one) (K.mul a2 (K.mul a2 a2)))) (K.mul (K.mul (K.add (K.add K.one K.one) K.one) (K.add (K.add K.one K.one) K.one)) (K.mul a2 a4))) (K.neg (K.mul (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (K.add (K.add K.one K.one) K.one) (K.add (K.add K.one K.one) K.one))) a6))
  lib_ring

/-- **p_6 (hence c_6) has weight 6 under x ↦ u^2 x.** -/
theorem p6_scale (u a2 a4 a6 : R) :
    p6 K (K.mul (K.mul u u) a2) (K.mul (K.mul (K.mul u u) (K.mul u u)) a4) (K.mul (K.mul (K.mul u u) (K.mul (K.mul u u) (K.mul u u))) a6) = K.mul (K.mul (K.mul u u) (K.mul (K.mul u u) (K.mul u u))) (p6 K a2 a4 a6) := by
  show K.add (K.add (K.neg (K.mul (K.add K.one K.one) (K.mul (K.mul (K.mul u u) a2) (K.mul (K.mul (K.mul u u) a2) (K.mul (K.mul u u) a2))))) (K.mul (K.mul (K.add (K.add K.one K.one) K.one) (K.add (K.add K.one K.one) K.one)) (K.mul (K.mul (K.mul u u) a2) (K.mul (K.mul (K.mul u u) (K.mul u u)) a4)))) (K.neg (K.mul (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (K.add (K.add K.one K.one) K.one) (K.add (K.add K.one K.one) K.one))) (K.mul (K.mul (K.mul u u) (K.mul (K.mul u u) (K.mul u u))) a6))) = K.mul (K.mul (K.mul u u) (K.mul (K.mul u u) (K.mul u u))) (K.add (K.add (K.neg (K.mul (K.add K.one K.one) (K.mul a2 (K.mul a2 a2)))) (K.mul (K.mul (K.add (K.add K.one K.one) K.one) (K.add (K.add K.one K.one) K.one)) (K.mul a2 a4))) (K.neg (K.mul (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (K.add (K.add K.one K.one) K.one) (K.add (K.add K.one K.one) K.one))) a6)))
  lib_ring

end

end WeierC6

#print axioms WeierC6.p6
#print axioms WeierC6.tA6
#print axioms WeierC6.p6_trans
#print axioms WeierC6.p6_scale
