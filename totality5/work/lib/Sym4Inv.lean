/-
  lib/Sym4Inv.lean — T46 shared library, cycle 552 (trace part of G249): trace of Sym⁴A (S4).

  Any commutative ring, A any 2×2, t = tr A, d = det A:
    tr_S4    tr S4 A = t⁴ − 3t²d + d²
  Lean 4 core only, no axioms.
-/
import lib.Sym22

namespace LibSym4Inv
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibSym22

variable {R : Type} (K : CRing R) (A : Nat → Nat → R)

/-- **tr S4 A = t⁴ − 3t²d + d².** -/
theorem tr_S4 : trace (toSemi K) 5 (S4 K A)
    = K.add (K.add (K.mul (K.mul (K.add (A 0 0) (A 1 1)) (K.add (A 0 0) (A 1 1))) (K.mul (K.add (A 0 0) (A 1 1)) (K.add (A 0 0) (A 1 1)))) (K.neg (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (K.mul (K.add (A 0 0) (A 1 1)) (K.add (A 0 0) (A 1 1))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))))))
        (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) := by
  show (K.add ((K.mul K.one (K.mul (K.mul (K.mul (A 0 0) (A 0 0)) (A 0 0)) (A 0 0)))) (K.add ((K.add (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (K.mul (K.mul (A 0 0) (A 0 0)) (A 0 1)) (A 1 0))) (K.mul K.one (K.mul (K.mul (K.mul (A 0 0) (A 0 0)) (A 0 0)) (A 1 1))))) (K.add ((K.add (K.add (K.mul K.one (K.mul (K.mul (K.mul (A 0 1) (A 0 1)) (A 1 0)) (A 1 0))) (K.mul (K.add (K.add (K.add K.one K.one) K.one) K.one) (K.mul (K.mul (K.mul (A 0 0) (A 0 1)) (A 1 0)) (A 1 1)))) (K.mul K.one (K.mul (K.mul (K.mul (A 0 0) (A 0 0)) (A 1 1)) (A 1 1))))) (K.add ((K.add (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (K.mul (K.mul (A 0 1) (A 1 0)) (A 1 1)) (A 1 1))) (K.mul K.one (K.mul (K.mul (K.mul (A 0 0) (A 1 1)) (A 1 1)) (A 1 1))))) (K.add ((K.mul K.one (K.mul (K.mul (K.mul (A 1 1) (A 1 1)) (A 1 1)) (A 1 1)))) K.zero))))) = _
  lib_ring

end LibSym4Inv

#print axioms LibSym4Inv.tr_S4
