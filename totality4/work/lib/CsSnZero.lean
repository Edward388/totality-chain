/-
  lib/CsSnZero.lean — T46 shared library: the cosine and sine partial sums at 0 (ordered field).
    cs_zero                 Σ_{k≤n} (−1)^k 0^{2k}/(2k)! = 1
    sn_zero                 Σ_{k<n} (−1)^k 0^{2k+1}/(2k+1)! = 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SinCosSeries
import lib.ExpZero

namespace LibCsSnZero
open DetChain LibRing LibCS LibGron LibCauchy LibExpCauchy LibSConvPoly LibLeibnizTest LibSinCosSeries LibExpZero

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P)

theorem cs_zero : ∀ n, cs K P F K.zero (n + 1) = K.one
  | 0 => by
    show K.add K.zero (K.mul K.one K.one) = K.one
    lib_ring
  | n + 1 => by
    show K.add (cs K P F K.zero (n + 1)) (K.mul (sgn K (n + 1)) (et K P F K.zero (2 * n + 1 + 1))) = K.one
    rw [cs_zero n, et_zero K P F (2 * n + 1)]; lib_ring

theorem sn_zero : ∀ n, sn K P F K.zero n = K.zero
  | 0 => rfl
  | n + 1 => by
    show K.add (sn K P F K.zero n) (K.mul (sgn K n) (et K P F K.zero (2 * n + 1))) = K.zero
    rw [sn_zero n, et_zero K P F (2 * n)]; lib_ring

end LibCsSnZero

#print axioms LibCsSnZero.cs_zero
#print axioms LibCsSnZero.sn_zero
