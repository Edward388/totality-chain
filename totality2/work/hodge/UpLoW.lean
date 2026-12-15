/-
  hodge/UpLoW.lean — HODGE goal HC-T1c-f2c (xv) (upper/lower pairs, the wedge): for the upper chart line
  z = [1 : q] (q = (a, b)) and the lower chart line w = loL q' m (q' = (c, d)) of hodge/P1OctMap, the wedge
  z0 w1 - z1 w0 is
    ( 2|q'|^2 + 2 - 2m - 2m (a c + b d),  -2m (b c - a d) ),
  so its squared length is (2|q'|^2 - 2m Re(q conj q') + 2(1 - m))^2 + 4 m^2 (b c - a d)^2; at m = 1 and q = q'
  it vanishes (hodge/EqMatch). This is the numerator of the angle bound for the upper/lower pairs.
    wedge_ul     the wedge
    wedge_sq     its squared length
  Lean 4 core plus hodge/P1OctMap. Proofs by hand.
-/
import hodge.P1OctMap

namespace UpLoW
open Open.HodgeF LibRat Open.RQ P1OctMap LibRing

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- The lower chart value D = 2|q'|^2 + 2 - 2m. -/
def dl (c d m : Q) : Q := A (A (A (A (M c c) (M d d)) (A (M c c) (M d d))) (A ratR.one ratR.one)) (N (A m m))

/-- **The wedge of [1 : q] and loL q' m.** -/
theorem wedge_ul (a b c d m : Q) :
    gsub (gmul (nthD (upL (a, b) m) 0 gzero) (nthD (loL (c, d) m) 1 gzero))
        (gmul (nthD (upL (a, b) m) 1 gzero) (nthD (loL (c, d) m) 0 gzero))
      = (A (dl c d m) (N (M (A m m) (A (M a c) (M b d)))), N (M (A m m) (A (M b c) (N (M a d))))) := by
  have e1 : A (A (M ratR.one (dl c d m)) (N (M ratR.zero ratR.zero))) (N (A (M a (M (A m m) c)) (N (M b (M (A m m) (N d))))))
      = A (dl c d m) (N (M (A m m) (A (M a c) (M b d)))) := by lib_ring
  have e2 : A (A (M ratR.one ratR.zero) (M ratR.zero (dl c d m))) (N (A (M a (M (A m m) (N d))) (M b (M (A m m) c))))
      = N (M (A m m) (A (M b c) (N (M a d)))) := by lib_ring
  show (A (A (M ratR.one (dl c d m)) (N (M ratR.zero ratR.zero))) (N (A (M a (M (A m m) c)) (N (M b (M (A m m) (N d)))))),
      A (A (M ratR.one ratR.zero) (M ratR.zero (dl c d m))) (N (A (M a (M (A m m) (N d))) (M b (M (A m m) c))))) = _
  rw [e1, e2]

/-- **The squared length of the wedge.** -/
theorem wedge_sq (a b c d m : Q) :
    gnorm2 (A (dl c d m) (N (M (A m m) (A (M a c) (M b d)))), N (M (A m m) (A (M b c) (N (M a d)))))
      = A (M (A (dl c d m) (N (M (A m m) (A (M a c) (M b d))))) (A (dl c d m) (N (M (A m m) (A (M a c) (M b d))))))
          (M (M (A m m) (A m m)) (M (A (M b c) (N (M a d))) (A (M b c) (N (M a d))))) := by
  show A (M (A (dl c d m) (N (M (A m m) (A (M a c) (M b d))))) (A (dl c d m) (N (M (A m m) (A (M a c) (M b d))))))
      (M (N (M (A m m) (A (M b c) (N (M a d))))) (N (M (A m m) (A (M b c) (N (M a d)))))) = _
  generalize dl c d m = D
  lib_ring

end UpLoW

#print axioms UpLoW.dl
#print axioms UpLoW.wedge_ul
#print axioms UpLoW.wedge_sq
