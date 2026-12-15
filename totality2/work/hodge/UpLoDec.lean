/-
  hodge/UpLoDec.lean — HODGE goal HC-T1c-f2c (xv) (upper/lower pairs, the decomposition along q'): for q = (a, b)
  and q' = (c, d) with s2 = c^2 + d^2, dot = a c + b d and cr = b c - a d,
    s2 a = dot c - cr d,   s2 b = dot d + cr c,
  so q is determined by its components along q' and along the rotated q'; the wedge of hodge/UpLoW has real part
  D - 2m dot and imaginary part -2m cr. Also the real part equals 2 (s2 - m dot) + 2 (1 - m).
    dec_a, dec_b     the decomposition
    re_split         D - 2m dot = 2 (s2 - m dot) + 2 (1 - m)
  Lean 4 core plus hodge/UpLoW. Proofs by hand.
-/
import hodge.UpLoW

namespace UpLoDec
open Open.HodgeF LibRat Open.RQ P1OctMap LibRing UpLoW

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **First coordinate along q' and its rotation.** -/
theorem dec_a (a b c d : Q) :
    M (A (M c c) (M d d)) a = A (M (A (M a c) (M b d)) c) (N (M (A (M b c) (N (M a d))) d)) := by
  lib_ring

/-- **Second coordinate along q' and its rotation.** -/
theorem dec_b (a b c d : Q) :
    M (A (M c c) (M d d)) b = A (M (A (M a c) (M b d)) d) (M (A (M b c) (N (M a d))) c) := by
  lib_ring

/-- **The real part of the wedge.** -/
theorem re_split (a b c d m : Q) :
    A (dl c d m) (N (M (A m m) (A (M a c) (M b d))))
      = A (A (A (M c c) (M d d)) (N (M m (A (M a c) (M b d)))))
          (A (A (A (M c c) (M d d)) (N (M m (A (M a c) (M b d))))) (A (A ratR.one ratR.one) (N (A m m)))) := by
  show A (A (A (A (A (M c c) (M d d)) (A (M c c) (M d d))) (A ratR.one ratR.one)) (N (A m m)))
      (N (M (A m m) (A (M a c) (M b d)))) = _
  lib_ring

end UpLoDec

#print axioms UpLoDec.dec_a
#print axioms UpLoDec.dec_b
#print axioms UpLoDec.re_split
