/-
  lang/ChordSym — LGL Shimura step, piece E10 (the chord sum is commutative). For points P_1 = (x_1, y_1),
  P_2 = (x_2, y_2) with d (x_1 − x_2) = 1, swapping the points uses d' = −d (d' (x_2 − x_1) = 1, swap_unit) and gives
  the same line and the same third point:
      slope(P_2, P_1) = slope(P_1, P_2),  c(P_2) = c(P_1),  x_3(P_2, P_1) = x_3(P_1, P_2)       (slope_swap, cs_swap, x3_swap)
  so P_1 + P_2 = P_2 + P_1 in the chord construction of lang/ChordPoint.
    swap_unit, slope_swap, cs_swap, x3_swap
  Lean 4 core plus lang/ChordPoint; proofs by hand (lib_ring), no axioms.
-/
import lang.ChordPoint

namespace ChordSym

open DetChain LibRing ChordThird ChordPoint

section
variable {R : Type} (K : CRing R)

theorem swap_unit (x1 x2 d : R) (hd : K.mul d (K.add x1 (K.neg x2)) = K.one) :
    K.mul (K.neg d) (K.add x2 (K.neg x1)) = K.one := by
  refine Eq.trans ?_ hd
  lib_ring

theorem slope_swap (y1 y2 d : R) : slope K y2 y1 (K.neg d) = slope K y1 y2 d := by
  unfold slope
  lib_ring

theorem cs_swap (x1 y1 x2 y2 d : R) (hd : K.mul d (K.add x1 (K.neg x2)) = K.one) :
    cs K x2 y2 (slope K y1 y2 d) = cs K x1 y1 (slope K y1 y2 d) := by
  have h := on_line2 K x1 y1 x2 y2 d hd
  calc cs K x2 y2 (slope K y1 y2 d) = K.add y2 (K.neg (K.mul (slope K y1 y2 d) x2)) := rfl
    _ = K.add (K.add (K.mul (slope K y1 y2 d) x2) (cs K x1 y1 (slope K y1 y2 d))) (K.neg (K.mul (slope K y1 y2 d) x2)) := by
        rw [h]
    _ = cs K x1 y1 (slope K y1 y2 d) := by lib_ring

theorem x3_swap (p x1 x2 : R) : x3 K p x2 x1 = x3 K p x1 x2 := by
  unfold x3
  lib_ring

end

end ChordSym

#print axioms ChordSym.swap_unit
#print axioms ChordSym.slope_swap
#print axioms ChordSym.cs_swap
#print axioms ChordSym.x3_swap
