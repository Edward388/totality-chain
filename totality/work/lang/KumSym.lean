/-
  lang/KumSym — LGL Shimura step, piece E10 (the Kummer biquadratic is symmetric). With C, B of lang/ChordKummer put
      W(x_1, x_2, x_3) = (x_1 − x_2)^2 x_3^2 − 2 C(x_1, x_2) x_3 + B(x_1, x_2)                        (kW)
  (lang/KumQuad: W(x(P), x(Q), x(P ± Q)) = 0). Then W is symmetric in all three variables:
      W(x_1, x_2, x_3) = W(x_2, x_1, x_3) = W(x_1, x_3, x_2) = W(x_3, x_2, x_1)                        (kW_12, kW_23, kW_13)
  so the relation "x_3 = x(P ± Q)" is symmetric in the three x-coordinates: the x-line shadow of P + Q + R = O, the
  key symmetry of the x-only route to associativity.
    kW, kW_12, kW_23, kW_13
  Lean 4 core plus lang/ChordKummer; proofs by hand (lib_ring), no axioms.
-/
import lang.ChordKummer

namespace KumSym

open DetChain LibRing ChordKummer

section
variable {R : Type} (K : CRing R)

def kW (a2 a4 a6 x1 x2 x3 : R) : R :=
  K.add (K.add (K.mul (K.mul (K.add x1 (K.neg x2)) (K.add x1 (K.neg x2))) (K.mul x3 x3))
    (K.neg (K.mul (K.mul (K.add K.one K.one) (kC K a2 a4 a6 x1 x2)) x3))) (kB K a2 a4 a6 x1 x2)

theorem kW_12 (a2 a4 a6 x1 x2 x3 : R) : kW K a2 a4 a6 x2 x1 x3 = kW K a2 a4 a6 x1 x2 x3 := by
  unfold kW kC kB
  lib_ring

theorem kW_23 (a2 a4 a6 x1 x2 x3 : R) : kW K a2 a4 a6 x1 x3 x2 = kW K a2 a4 a6 x1 x2 x3 := by
  unfold kW kC kB
  lib_ring

theorem kW_13 (a2 a4 a6 x1 x2 x3 : R) : kW K a2 a4 a6 x3 x2 x1 = kW K a2 a4 a6 x1 x2 x3 := by
  unfold kW kC kB
  lib_ring

end

end KumSym

#print axioms KumSym.kW
#print axioms KumSym.kW_12
#print axioms KumSym.kW_23
#print axioms KumSym.kW_13
