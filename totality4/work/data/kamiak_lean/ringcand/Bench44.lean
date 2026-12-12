/- Benchmark for the lib_ring normalizer (cycle 44 shape): an unsorted product of a sum, checked by kernel reduction. -/
import lib.RingTac

namespace Bench44
open DetChain LibRing

variable {R : Type} (K : CRing R)

theorem b44 (x y z w : R) :
    K.mul (LibRing.pw K (K.add (K.add (K.add x y) z) w) 5) (LibRing.sub K x y)
      = K.mul (LibRing.pw K (K.add (K.add (K.add x y) z) w) 4)
          (K.mul (K.add (K.add (K.add x y) z) w) (LibRing.sub K x y)) := by
  lib_ring

end Bench44
