/-
  lib/ORingNear.lean — T46 shared library, cycle 168: agent3's Near (x ≤ y + ε ∧ y ≤ x + ε, O.le) ↔ LibCauchy.Close (posOf O).

    close_of_near     O.le x (y + ε) ∧ O.le y (x + ε) ⇒ Close (posOf O) ε x y
    near_of_close     converse
  (same form as totality3 ym/SymLimit.Near — so LibCauchy's Cauchy sequence / ≈ / product theorems apply to the limit arguments there.)
  Lean 4 core only, no axioms.
-/
import lib.ORingBridge
import lib.CauchySeq

namespace LibORNear
open DetChain LibRing LibCS LibGron LibCauchy

variable {R : Type} (K : CRing R) (O : YMChain.ORing K)

theorem close_of_near {x y ε : R} (h : O.le x (K.add y ε) ∧ O.le y (K.add x ε)) : Close K (LibORB.posOf K O) ε x y := by
  constructor
  · apply LibORB.ofO K O
    have := LibORB.zero_le_sub K O h.1
    apply LibORB.le_of_zero_le_sub K O
    rw [show K.add ε (K.neg (sub K x y)) = K.add (K.add y ε) (K.neg x) by lib_ring]; exact this
  · apply LibORB.ofO K O
    have := LibORB.zero_le_sub K O h.2
    apply LibORB.le_of_zero_le_sub K O
    rw [show K.add ε (K.neg (sub K y x)) = K.add (K.add x ε) (K.neg y) by lib_ring]; exact this

theorem near_of_close {x y ε : R} (h : Close K (LibORB.posOf K O) ε x y) : O.le x (K.add y ε) ∧ O.le y (K.add x ε) := by
  constructor
  · have := LibORB.zero_le_sub K O (LibORB.toO K O h.1)
    apply LibORB.le_of_zero_le_sub K O
    rw [show K.add (K.add y ε) (K.neg x) = K.add ε (K.neg (sub K x y)) by lib_ring]; exact this
  · have := LibORB.zero_le_sub K O (LibORB.toO K O h.2)
    apply LibORB.le_of_zero_le_sub K O
    rw [show K.add (K.add x ε) (K.neg y) = K.add ε (K.neg (sub K y x)) by lib_ring]; exact this

end LibORNear

#print axioms LibORNear.close_of_near
#print axioms LibORNear.near_of_close
