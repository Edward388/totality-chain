/-
  hodge/SegAngle.lean — HODGE goal HC-T1d-2c-7b-4 (onto of the P^1 x P^1 product, the angle of Segre points): by
  Lagrange's identity in C^2 and C^4 (lag2, lag2n, lag4) and <p (x) q, r (x) s> = <p, r> <q, s> (dot4R, dot4I),
  the wedge sum of two Segre points is
      2 (|p|^2|r|^2 |q|^2|s|^2 - |<p, r>|^2 |<q, s>|^2),
  so angles e1 between p, r and e2 between q, s give the angle e1 + e2 between their Segre points, at one index
  (seg_angN2) and in the limit (seg_angle). This carries the P^1 onto clause (hodge/OctOntoP) to the product.
    lag2, lag2n, lag4   Lagrange identities
    dot4R, dot4I        the inner product of Segre points
    seg_angN2           the angle at one index
    seg_angle           AngleLe p r e1 -> AngleLe q s e2 -> AngleLe (segre p q) (segre r s) (e1 + e2)
  Lean 4 core plus hodge/SegreP, hodge/AngMono, hodge/CoefClose. Proofs by hand.
-/
import hodge.SegreP
import hodge.AngMono
import hodge.CoefClose
import hodge.PpLip
import lib.CauchySeq

namespace SegAngle
open Open.HodgeF LibRat Open.RQ LibRing

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- Re <x, y> = Re (x conj y). -/
def dotR (x y : GQ) : Q := A (M x.1 y.1) (M x.2 y.2)

/-- Im <x, y> = Im (x conj y). -/
def dotI (x y : GQ) : Q := A (M x.2 y.1) (N (M x.1 y.2))

/-- **The two-dimensional wedge sum is twice one square.** -/
theorem lag2 (p0 p1 r0 r1 : GQ) :
    (A (A (A (A ratR.zero (gnorm2 (gsub (gmul p0 r0) (gmul p0 r0)))) (gnorm2 (gsub (gmul p0 r1) (gmul p1 r0)))) (gnorm2 (gsub (gmul p1 r0) (gmul p0 r1)))) (gnorm2 (gsub (gmul p1 r1) (gmul p1 r1)))) = M (A ratR.one ratR.one) (gnorm2 (gsub (gmul p0 r1) (gmul p1 r0))) := by
  show (A (A (A (A ratR.zero (A (M (A (A (M p0.1 r0.1) (N (M p0.2 r0.2))) (N (A (M p0.1 r0.1) (N (M p0.2 r0.2))))) (A (A (M p0.1 r0.1) (N (M p0.2 r0.2))) (N (A (M p0.1 r0.1) (N (M p0.2 r0.2)))))) (M (A (A (M p0.1 r0.2) (M p0.2 r0.1)) (N (A (M p0.1 r0.2) (M p0.2 r0.1)))) (A (A (M p0.1 r0.2) (M p0.2 r0.1)) (N (A (M p0.1 r0.2) (M p0.2 r0.1))))))) (A (M (A (A (M p0.1 r1.1) (N (M p0.2 r1.2))) (N (A (M p1.1 r0.1) (N (M p1.2 r0.2))))) (A (A (M p0.1 r1.1) (N (M p0.2 r1.2))) (N (A (M p1.1 r0.1) (N (M p1.2 r0.2)))))) (M (A (A (M p0.1 r1.2) (M p0.2 r1.1)) (N (A (M p1.1 r0.2) (M p1.2 r0.1)))) (A (A (M p0.1 r1.2) (M p0.2 r1.1)) (N (A (M p1.1 r0.2) (M p1.2 r0.1))))))) (A (M (A (A (M p1.1 r0.1) (N (M p1.2 r0.2))) (N (A (M p0.1 r1.1) (N (M p0.2 r1.2))))) (A (A (M p1.1 r0.1) (N (M p1.2 r0.2))) (N (A (M p0.1 r1.1) (N (M p0.2 r1.2)))))) (M (A (A (M p1.1 r0.2) (M p1.2 r0.1)) (N (A (M p0.1 r1.2) (M p0.2 r1.1)))) (A (A (M p1.1 r0.2) (M p1.2 r0.1)) (N (A (M p0.1 r1.2) (M p0.2 r1.1))))))) (A (M (A (A (M p1.1 r1.1) (N (M p1.2 r1.2))) (N (A (M p1.1 r1.1) (N (M p1.2 r1.2))))) (A (A (M p1.1 r1.1) (N (M p1.2 r1.2))) (N (A (M p1.1 r1.1) (N (M p1.2 r1.2)))))) (M (A (A (M p1.1 r1.2) (M p1.2 r1.1)) (N (A (M p1.1 r1.2) (M p1.2 r1.1)))) (A (A (M p1.1 r1.2) (M p1.2 r1.1)) (N (A (M p1.1 r1.2) (M p1.2 r1.1))))))) = M (A ratR.one ratR.one) (A (M (A (A (M p0.1 r1.1) (N (M p0.2 r1.2))) (N (A (M p1.1 r0.1) (N (M p1.2 r0.2))))) (A (A (M p0.1 r1.1) (N (M p0.2 r1.2))) (N (A (M p1.1 r0.1) (N (M p1.2 r0.2)))))) (M (A (A (M p0.1 r1.2) (M p0.2 r1.1)) (N (A (M p1.1 r0.2) (M p1.2 r0.1)))) (A (A (M p0.1 r1.2) (M p0.2 r1.1)) (N (A (M p1.1 r0.2) (M p1.2 r0.1))))))
  lib_ring

/-- **Lagrange's identity in C^2: |p|^2 |r|^2 = |<p, r>|^2 + |p0 r1 - p1 r0|^2.** -/
theorem lag2n (p0 p1 r0 r1 : GQ) :
    M (A (A ratR.zero (gnorm2 p0)) (gnorm2 p1)) (A (A ratR.zero (gnorm2 r0)) (gnorm2 r1))
      = A (A (M (A (dotR p0 r0) (dotR p1 r1)) (A (dotR p0 r0) (dotR p1 r1))) (M (A (dotI p0 r0) (dotI p1 r1)) (A (dotI p0 r0) (dotI p1 r1)))) (gnorm2 (gsub (gmul p0 r1) (gmul p1 r0))) := by
  show M (A (A ratR.zero (A (M p0.1 p0.1) (M p0.2 p0.2))) (A (M p1.1 p1.1) (M p1.2 p1.2))) (A (A ratR.zero (A (M r0.1 r0.1) (M r0.2 r0.2))) (A (M r1.1 r1.1) (M r1.2 r1.2)))
      = A (A (M (A (A (M p0.1 r0.1) (M p0.2 r0.2)) (A (M p1.1 r1.1) (M p1.2 r1.2))) (A (A (M p0.1 r0.1) (M p0.2 r0.2)) (A (M p1.1 r1.1) (M p1.2 r1.2)))) (M (A (A (M p0.2 r0.1) (N (M p0.1 r0.2))) (A (M p1.2 r1.1) (N (M p1.1 r1.2)))) (A (A (M p0.2 r0.1) (N (M p0.1 r0.2))) (A (M p1.2 r1.1) (N (M p1.1 r1.2)))))) (A (M (A (A (M p0.1 r1.1) (N (M p0.2 r1.2))) (N (A (M p1.1 r0.1) (N (M p1.2 r0.2))))) (A (A (M p0.1 r1.1) (N (M p0.2 r1.2))) (N (A (M p1.1 r0.1) (N (M p1.2 r0.2)))))) (M (A (A (M p0.1 r1.2) (M p0.2 r1.1)) (N (A (M p1.1 r0.2) (M p1.2 r0.1)))) (A (A (M p0.1 r1.2) (M p0.2 r1.1)) (N (A (M p1.1 r0.2) (M p1.2 r0.1))))))
  lib_ring

/-- **Lagrange's identity in C^4: the wedge sum is 2 (|P|^2 |R|^2 - |<P, R>|^2).** -/
theorem lag4 (P0 P1 P2 P3 R0 R1 R2 R3 : GQ) :
    (A (A (A (A (A (A (A (A (A (A (A (A (A (A (A (A ratR.zero (gnorm2 (gsub (gmul P0 R0) (gmul P0 R0)))) (gnorm2 (gsub (gmul P0 R1) (gmul P1 R0)))) (gnorm2 (gsub (gmul P0 R2) (gmul P2 R0)))) (gnorm2 (gsub (gmul P0 R3) (gmul P3 R0)))) (gnorm2 (gsub (gmul P1 R0) (gmul P0 R1)))) (gnorm2 (gsub (gmul P1 R1) (gmul P1 R1)))) (gnorm2 (gsub (gmul P1 R2) (gmul P2 R1)))) (gnorm2 (gsub (gmul P1 R3) (gmul P3 R1)))) (gnorm2 (gsub (gmul P2 R0) (gmul P0 R2)))) (gnorm2 (gsub (gmul P2 R1) (gmul P1 R2)))) (gnorm2 (gsub (gmul P2 R2) (gmul P2 R2)))) (gnorm2 (gsub (gmul P2 R3) (gmul P3 R2)))) (gnorm2 (gsub (gmul P3 R0) (gmul P0 R3)))) (gnorm2 (gsub (gmul P3 R1) (gmul P1 R3)))) (gnorm2 (gsub (gmul P3 R2) (gmul P2 R3)))) (gnorm2 (gsub (gmul P3 R3) (gmul P3 R3))))
      = M (A ratR.one ratR.one) (A (M (A (A (A (A ratR.zero (gnorm2 P0)) (gnorm2 P1)) (gnorm2 P2)) (gnorm2 P3)) (A (A (A (A ratR.zero (gnorm2 R0)) (gnorm2 R1)) (gnorm2 R2)) (gnorm2 R3))) (N (A (M (A (A (A (dotR P0 R0) (dotR P1 R1)) (dotR P2 R2)) (dotR P3 R3)) (A (A (A (dotR P0 R0) (dotR P1 R1)) (dotR P2 R2)) (dotR P3 R3))) (M (A (A (A (dotI P0 R0) (dotI P1 R1)) (dotI P2 R2)) (dotI P3 R3)) (A (A (A (dotI P0 R0) (dotI P1 R1)) (dotI P2 R2)) (dotI P3 R3)))))) := by
  show (A (A (A (A (A (A (A (A (A (A (A (A (A (A (A (A ratR.zero (A (M (A (A (M P0.1 R0.1) (N (M P0.2 R0.2))) (N (A (M P0.1 R0.1) (N (M P0.2 R0.2))))) (A (A (M P0.1 R0.1) (N (M P0.2 R0.2))) (N (A (M P0.1 R0.1) (N (M P0.2 R0.2)))))) (M (A (A (M P0.1 R0.2) (M P0.2 R0.1)) (N (A (M P0.1 R0.2) (M P0.2 R0.1)))) (A (A (M P0.1 R0.2) (M P0.2 R0.1)) (N (A (M P0.1 R0.2) (M P0.2 R0.1))))))) (A (M (A (A (M P0.1 R1.1) (N (M P0.2 R1.2))) (N (A (M P1.1 R0.1) (N (M P1.2 R0.2))))) (A (A (M P0.1 R1.1) (N (M P0.2 R1.2))) (N (A (M P1.1 R0.1) (N (M P1.2 R0.2)))))) (M (A (A (M P0.1 R1.2) (M P0.2 R1.1)) (N (A (M P1.1 R0.2) (M P1.2 R0.1)))) (A (A (M P0.1 R1.2) (M P0.2 R1.1)) (N (A (M P1.1 R0.2) (M P1.2 R0.1))))))) (A (M (A (A (M P0.1 R2.1) (N (M P0.2 R2.2))) (N (A (M P2.1 R0.1) (N (M P2.2 R0.2))))) (A (A (M P0.1 R2.1) (N (M P0.2 R2.2))) (N (A (M P2.1 R0.1) (N (M P2.2 R0.2)))))) (M (A (A (M P0.1 R2.2) (M P0.2 R2.1)) (N (A (M P2.1 R0.2) (M P2.2 R0.1)))) (A (A (M P0.1 R2.2) (M P0.2 R2.1)) (N (A (M P2.1 R0.2) (M P2.2 R0.1))))))) (A (M (A (A (M P0.1 R3.1) (N (M P0.2 R3.2))) (N (A (M P3.1 R0.1) (N (M P3.2 R0.2))))) (A (A (M P0.1 R3.1) (N (M P0.2 R3.2))) (N (A (M P3.1 R0.1) (N (M P3.2 R0.2)))))) (M (A (A (M P0.1 R3.2) (M P0.2 R3.1)) (N (A (M P3.1 R0.2) (M P3.2 R0.1)))) (A (A (M P0.1 R3.2) (M P0.2 R3.1)) (N (A (M P3.1 R0.2) (M P3.2 R0.1))))))) (A (M (A (A (M P1.1 R0.1) (N (M P1.2 R0.2))) (N (A (M P0.1 R1.1) (N (M P0.2 R1.2))))) (A (A (M P1.1 R0.1) (N (M P1.2 R0.2))) (N (A (M P0.1 R1.1) (N (M P0.2 R1.2)))))) (M (A (A (M P1.1 R0.2) (M P1.2 R0.1)) (N (A (M P0.1 R1.2) (M P0.2 R1.1)))) (A (A (M P1.1 R0.2) (M P1.2 R0.1)) (N (A (M P0.1 R1.2) (M P0.2 R1.1))))))) (A (M (A (A (M P1.1 R1.1) (N (M P1.2 R1.2))) (N (A (M P1.1 R1.1) (N (M P1.2 R1.2))))) (A (A (M P1.1 R1.1) (N (M P1.2 R1.2))) (N (A (M P1.1 R1.1) (N (M P1.2 R1.2)))))) (M (A (A (M P1.1 R1.2) (M P1.2 R1.1)) (N (A (M P1.1 R1.2) (M P1.2 R1.1)))) (A (A (M P1.1 R1.2) (M P1.2 R1.1)) (N (A (M P1.1 R1.2) (M P1.2 R1.1))))))) (A (M (A (A (M P1.1 R2.1) (N (M P1.2 R2.2))) (N (A (M P2.1 R1.1) (N (M P2.2 R1.2))))) (A (A (M P1.1 R2.1) (N (M P1.2 R2.2))) (N (A (M P2.1 R1.1) (N (M P2.2 R1.2)))))) (M (A (A (M P1.1 R2.2) (M P1.2 R2.1)) (N (A (M P2.1 R1.2) (M P2.2 R1.1)))) (A (A (M P1.1 R2.2) (M P1.2 R2.1)) (N (A (M P2.1 R1.2) (M P2.2 R1.1))))))) (A (M (A (A (M P1.1 R3.1) (N (M P1.2 R3.2))) (N (A (M P3.1 R1.1) (N (M P3.2 R1.2))))) (A (A (M P1.1 R3.1) (N (M P1.2 R3.2))) (N (A (M P3.1 R1.1) (N (M P3.2 R1.2)))))) (M (A (A (M P1.1 R3.2) (M P1.2 R3.1)) (N (A (M P3.1 R1.2) (M P3.2 R1.1)))) (A (A (M P1.1 R3.2) (M P1.2 R3.1)) (N (A (M P3.1 R1.2) (M P3.2 R1.1))))))) (A (M (A (A (M P2.1 R0.1) (N (M P2.2 R0.2))) (N (A (M P0.1 R2.1) (N (M P0.2 R2.2))))) (A (A (M P2.1 R0.1) (N (M P2.2 R0.2))) (N (A (M P0.1 R2.1) (N (M P0.2 R2.2)))))) (M (A (A (M P2.1 R0.2) (M P2.2 R0.1)) (N (A (M P0.1 R2.2) (M P0.2 R2.1)))) (A (A (M P2.1 R0.2) (M P2.2 R0.1)) (N (A (M P0.1 R2.2) (M P0.2 R2.1))))))) (A (M (A (A (M P2.1 R1.1) (N (M P2.2 R1.2))) (N (A (M P1.1 R2.1) (N (M P1.2 R2.2))))) (A (A (M P2.1 R1.1) (N (M P2.2 R1.2))) (N (A (M P1.1 R2.1) (N (M P1.2 R2.2)))))) (M (A (A (M P2.1 R1.2) (M P2.2 R1.1)) (N (A (M P1.1 R2.2) (M P1.2 R2.1)))) (A (A (M P2.1 R1.2) (M P2.2 R1.1)) (N (A (M P1.1 R2.2) (M P1.2 R2.1))))))) (A (M (A (A (M P2.1 R2.1) (N (M P2.2 R2.2))) (N (A (M P2.1 R2.1) (N (M P2.2 R2.2))))) (A (A (M P2.1 R2.1) (N (M P2.2 R2.2))) (N (A (M P2.1 R2.1) (N (M P2.2 R2.2)))))) (M (A (A (M P2.1 R2.2) (M P2.2 R2.1)) (N (A (M P2.1 R2.2) (M P2.2 R2.1)))) (A (A (M P2.1 R2.2) (M P2.2 R2.1)) (N (A (M P2.1 R2.2) (M P2.2 R2.1))))))) (A (M (A (A (M P2.1 R3.1) (N (M P2.2 R3.2))) (N (A (M P3.1 R2.1) (N (M P3.2 R2.2))))) (A (A (M P2.1 R3.1) (N (M P2.2 R3.2))) (N (A (M P3.1 R2.1) (N (M P3.2 R2.2)))))) (M (A (A (M P2.1 R3.2) (M P2.2 R3.1)) (N (A (M P3.1 R2.2) (M P3.2 R2.1)))) (A (A (M P2.1 R3.2) (M P2.2 R3.1)) (N (A (M P3.1 R2.2) (M P3.2 R2.1))))))) (A (M (A (A (M P3.1 R0.1) (N (M P3.2 R0.2))) (N (A (M P0.1 R3.1) (N (M P0.2 R3.2))))) (A (A (M P3.1 R0.1) (N (M P3.2 R0.2))) (N (A (M P0.1 R3.1) (N (M P0.2 R3.2)))))) (M (A (A (M P3.1 R0.2) (M P3.2 R0.1)) (N (A (M P0.1 R3.2) (M P0.2 R3.1)))) (A (A (M P3.1 R0.2) (M P3.2 R0.1)) (N (A (M P0.1 R3.2) (M P0.2 R3.1))))))) (A (M (A (A (M P3.1 R1.1) (N (M P3.2 R1.2))) (N (A (M P1.1 R3.1) (N (M P1.2 R3.2))))) (A (A (M P3.1 R1.1) (N (M P3.2 R1.2))) (N (A (M P1.1 R3.1) (N (M P1.2 R3.2)))))) (M (A (A (M P3.1 R1.2) (M P3.2 R1.1)) (N (A (M P1.1 R3.2) (M P1.2 R3.1)))) (A (A (M P3.1 R1.2) (M P3.2 R1.1)) (N (A (M P1.1 R3.2) (M P1.2 R3.1))))))) (A (M (A (A (M P3.1 R2.1) (N (M P3.2 R2.2))) (N (A (M P2.1 R3.1) (N (M P2.2 R3.2))))) (A (A (M P3.1 R2.1) (N (M P3.2 R2.2))) (N (A (M P2.1 R3.1) (N (M P2.2 R3.2)))))) (M (A (A (M P3.1 R2.2) (M P3.2 R2.1)) (N (A (M P2.1 R3.2) (M P2.2 R3.1)))) (A (A (M P3.1 R2.2) (M P3.2 R2.1)) (N (A (M P2.1 R3.2) (M P2.2 R3.1))))))) (A (M (A (A (M P3.1 R3.1) (N (M P3.2 R3.2))) (N (A (M P3.1 R3.1) (N (M P3.2 R3.2))))) (A (A (M P3.1 R3.1) (N (M P3.2 R3.2))) (N (A (M P3.1 R3.1) (N (M P3.2 R3.2)))))) (M (A (A (M P3.1 R3.2) (M P3.2 R3.1)) (N (A (M P3.1 R3.2) (M P3.2 R3.1)))) (A (A (M P3.1 R3.2) (M P3.2 R3.1)) (N (A (M P3.1 R3.2) (M P3.2 R3.1)))))))
      = M (A ratR.one ratR.one) (A (M (A (A (A (A ratR.zero (A (M P0.1 P0.1) (M P0.2 P0.2))) (A (M P1.1 P1.1) (M P1.2 P1.2))) (A (M P2.1 P2.1) (M P2.2 P2.2))) (A (M P3.1 P3.1) (M P3.2 P3.2))) (A (A (A (A ratR.zero (A (M R0.1 R0.1) (M R0.2 R0.2))) (A (M R1.1 R1.1) (M R1.2 R1.2))) (A (M R2.1 R2.1) (M R2.2 R2.2))) (A (M R3.1 R3.1) (M R3.2 R3.2)))) (N (A (M (A (A (A (A (M P0.1 R0.1) (M P0.2 R0.2)) (A (M P1.1 R1.1) (M P1.2 R1.2))) (A (M P2.1 R2.1) (M P2.2 R2.2))) (A (M P3.1 R3.1) (M P3.2 R3.2))) (A (A (A (A (M P0.1 R0.1) (M P0.2 R0.2)) (A (M P1.1 R1.1) (M P1.2 R1.2))) (A (M P2.1 R2.1) (M P2.2 R2.2))) (A (M P3.1 R3.1) (M P3.2 R3.2)))) (M (A (A (A (A (M P0.2 R0.1) (N (M P0.1 R0.2))) (A (M P1.2 R1.1) (N (M P1.1 R1.2)))) (A (M P2.2 R2.1) (N (M P2.1 R2.2)))) (A (M P3.2 R3.1) (N (M P3.1 R3.2)))) (A (A (A (A (M P0.2 R0.1) (N (M P0.1 R0.2))) (A (M P1.2 R1.1) (N (M P1.1 R1.2)))) (A (M P2.2 R2.1) (N (M P2.1 R2.2)))) (A (M P3.2 R3.1) (N (M P3.1 R3.2))))))))
  lib_ring

/-- **The real part of <p (x) q, r (x) s> is Re(<p, r> <q, s>).** -/
theorem dot4R (p0 p1 q0 q1 r0 r1 s0 s1 : GQ) :
    (A (A (A (dotR (gmul p0 q0) (gmul r0 s0)) (dotR (gmul p0 q1) (gmul r0 s1))) (dotR (gmul p1 q0) (gmul r1 s0))) (dotR (gmul p1 q1) (gmul r1 s1))) = A (M (A (dotR p0 r0) (dotR p1 r1)) (A (dotR q0 s0) (dotR q1 s1))) (N (M (A (dotI p0 r0) (dotI p1 r1)) (A (dotI q0 s0) (dotI q1 s1)))) := by
  show (A (A (A (A (M (A (M p0.1 q0.1) (N (M p0.2 q0.2))) (A (M r0.1 s0.1) (N (M r0.2 s0.2)))) (M (A (M p0.1 q0.2) (M p0.2 q0.1)) (A (M r0.1 s0.2) (M r0.2 s0.1)))) (A (M (A (M p0.1 q1.1) (N (M p0.2 q1.2))) (A (M r0.1 s1.1) (N (M r0.2 s1.2)))) (M (A (M p0.1 q1.2) (M p0.2 q1.1)) (A (M r0.1 s1.2) (M r0.2 s1.1))))) (A (M (A (M p1.1 q0.1) (N (M p1.2 q0.2))) (A (M r1.1 s0.1) (N (M r1.2 s0.2)))) (M (A (M p1.1 q0.2) (M p1.2 q0.1)) (A (M r1.1 s0.2) (M r1.2 s0.1))))) (A (M (A (M p1.1 q1.1) (N (M p1.2 q1.2))) (A (M r1.1 s1.1) (N (M r1.2 s1.2)))) (M (A (M p1.1 q1.2) (M p1.2 q1.1)) (A (M r1.1 s1.2) (M r1.2 s1.1))))) = A (M (A (A (M p0.1 r0.1) (M p0.2 r0.2)) (A (M p1.1 r1.1) (M p1.2 r1.2))) (A (A (M q0.1 s0.1) (M q0.2 s0.2)) (A (M q1.1 s1.1) (M q1.2 s1.2)))) (N (M (A (A (M p0.2 r0.1) (N (M p0.1 r0.2))) (A (M p1.2 r1.1) (N (M p1.1 r1.2)))) (A (A (M q0.2 s0.1) (N (M q0.1 s0.2))) (A (M q1.2 s1.1) (N (M q1.1 s1.2))))))
  lib_ring

/-- **The imaginary part of <p (x) q, r (x) s> is Im(<p, r> <q, s>).** -/
theorem dot4I (p0 p1 q0 q1 r0 r1 s0 s1 : GQ) :
    (A (A (A (dotI (gmul p0 q0) (gmul r0 s0)) (dotI (gmul p0 q1) (gmul r0 s1))) (dotI (gmul p1 q0) (gmul r1 s0))) (dotI (gmul p1 q1) (gmul r1 s1))) = A (M (A (dotR p0 r0) (dotR p1 r1)) (A (dotI q0 s0) (dotI q1 s1))) (M (A (dotI p0 r0) (dotI p1 r1)) (A (dotR q0 s0) (dotR q1 s1))) := by
  show (A (A (A (A (M (A (M p0.1 q0.2) (M p0.2 q0.1)) (A (M r0.1 s0.1) (N (M r0.2 s0.2)))) (N (M (A (M p0.1 q0.1) (N (M p0.2 q0.2))) (A (M r0.1 s0.2) (M r0.2 s0.1))))) (A (M (A (M p0.1 q1.2) (M p0.2 q1.1)) (A (M r0.1 s1.1) (N (M r0.2 s1.2)))) (N (M (A (M p0.1 q1.1) (N (M p0.2 q1.2))) (A (M r0.1 s1.2) (M r0.2 s1.1)))))) (A (M (A (M p1.1 q0.2) (M p1.2 q0.1)) (A (M r1.1 s0.1) (N (M r1.2 s0.2)))) (N (M (A (M p1.1 q0.1) (N (M p1.2 q0.2))) (A (M r1.1 s0.2) (M r1.2 s0.1)))))) (A (M (A (M p1.1 q1.2) (M p1.2 q1.1)) (A (M r1.1 s1.1) (N (M r1.2 s1.2)))) (N (M (A (M p1.1 q1.1) (N (M p1.2 q1.2))) (A (M r1.1 s1.2) (M r1.2 s1.1)))))) = A (M (A (A (M p0.1 r0.1) (M p0.2 r0.2)) (A (M p1.1 r1.1) (M p1.2 r1.2))) (A (A (M q0.2 s0.1) (N (M q0.1 s0.2))) (A (M q1.2 s1.1) (N (M q1.1 s1.2))))) (M (A (A (M p0.2 r0.1) (N (M p0.1 r0.2))) (A (M p1.2 r1.1) (N (M p1.1 r1.2)))) (A (A (M q0.1 s0.1) (M q0.2 s0.2)) (A (M q1.1 s1.1) (M q1.2 s1.2))))
  lib_ring

/-- **The angle of Segre products at one index: angles e1 and e2 of the factors give e1 + e2.** -/
theorem seg_angN2 (p0 p1 q0 q1 r0 r1 s0 s1 : GQ) (e1 e2 : Q) (he1 : ratPos.nn e1) (he2 : ratPos.nn e2)
    (h1 : AngleLeN [p0, p1] [r0, r1] e1) (h2 : AngleLeN [q0, q1] [s0, s1] e2) :
    AngleLeN [gmul p0 q0, gmul p0 q1, gmul p1 q0, gmul p1 q1] [gmul r0 s0, gmul r0 s1, gmul r1 s0, gmul r1 s1] (addQ e1 e2) := by
  have k1 : ratPos.nn (A (M (M e1 e1) (M (A (A ratR.zero (gnorm2 p0)) (gnorm2 p1)) (A (A ratR.zero (gnorm2 r0)) (gnorm2 r1)))) (N (A (A (A (A ratR.zero (gnorm2 (gsub (gmul p0 r0) (gmul p0 r0)))) (gnorm2 (gsub (gmul p0 r1) (gmul p1 r0)))) (gnorm2 (gsub (gmul p1 r0) (gmul p0 r1)))) (gnorm2 (gsub (gmul p1 r1) (gmul p1 r1)))))) := QLe.nn_sub_of_le h1
  have k2 : ratPos.nn (A (M (M e2 e2) (M (A (A ratR.zero (gnorm2 q0)) (gnorm2 q1)) (A (A ratR.zero (gnorm2 s0)) (gnorm2 s1)))) (N (A (A (A (A ratR.zero (gnorm2 (gsub (gmul q0 s0) (gmul q0 s0)))) (gnorm2 (gsub (gmul q0 s1) (gmul q1 s0)))) (gnorm2 (gsub (gmul q1 s0) (gmul q0 s1)))) (gnorm2 (gsub (gmul q1 s1) (gmul q1 s1)))))) := QLe.nn_sub_of_le h2
  rw [lag2 p0 p1 r0 r1, lag2n p0 p1 r0 r1] at k1
  rw [lag2 q0 q1 s0 s1, lag2n q0 q1 s0 s1] at k2
  apply QLe.le_of_nn_sub
  show ratPos.nn (A (M (M (A e1 e2) (A e1 e2)) (M (A (A (A (A ratR.zero (gnorm2 (gmul p0 q0))) (gnorm2 (gmul p0 q1))) (gnorm2 (gmul p1 q0))) (gnorm2 (gmul p1 q1))) (A (A (A (A ratR.zero (gnorm2 (gmul r0 s0))) (gnorm2 (gmul r0 s1))) (gnorm2 (gmul r1 s0))) (gnorm2 (gmul r1 s1))))) (N (A (A (A (A (A (A (A (A (A (A (A (A (A (A (A (A ratR.zero (gnorm2 (gsub (gmul (gmul p0 q0) (gmul r0 s0)) (gmul (gmul p0 q0) (gmul r0 s0))))) (gnorm2 (gsub (gmul (gmul p0 q0) (gmul r0 s1)) (gmul (gmul p0 q1) (gmul r0 s0))))) (gnorm2 (gsub (gmul (gmul p0 q0) (gmul r1 s0)) (gmul (gmul p1 q0) (gmul r0 s0))))) (gnorm2 (gsub (gmul (gmul p0 q0) (gmul r1 s1)) (gmul (gmul p1 q1) (gmul r0 s0))))) (gnorm2 (gsub (gmul (gmul p0 q1) (gmul r0 s0)) (gmul (gmul p0 q0) (gmul r0 s1))))) (gnorm2 (gsub (gmul (gmul p0 q1) (gmul r0 s1)) (gmul (gmul p0 q1) (gmul r0 s1))))) (gnorm2 (gsub (gmul (gmul p0 q1) (gmul r1 s0)) (gmul (gmul p1 q0) (gmul r0 s1))))) (gnorm2 (gsub (gmul (gmul p0 q1) (gmul r1 s1)) (gmul (gmul p1 q1) (gmul r0 s1))))) (gnorm2 (gsub (gmul (gmul p1 q0) (gmul r0 s0)) (gmul (gmul p0 q0) (gmul r1 s0))))) (gnorm2 (gsub (gmul (gmul p1 q0) (gmul r0 s1)) (gmul (gmul p0 q1) (gmul r1 s0))))) (gnorm2 (gsub (gmul (gmul p1 q0) (gmul r1 s0)) (gmul (gmul p1 q0) (gmul r1 s0))))) (gnorm2 (gsub (gmul (gmul p1 q0) (gmul r1 s1)) (gmul (gmul p1 q1) (gmul r1 s0))))) (gnorm2 (gsub (gmul (gmul p1 q1) (gmul r0 s0)) (gmul (gmul p0 q0) (gmul r1 s1))))) (gnorm2 (gsub (gmul (gmul p1 q1) (gmul r0 s1)) (gmul (gmul p0 q1) (gmul r1 s1))))) (gnorm2 (gsub (gmul (gmul p1 q1) (gmul r1 s0)) (gmul (gmul p1 q0) (gmul r1 s1))))) (gnorm2 (gsub (gmul (gmul p1 q1) (gmul r1 s1)) (gmul (gmul p1 q1) (gmul r1 s1)))))))
  rw [lag4 (gmul p0 q0) (gmul p0 q1) (gmul p1 q0) (gmul p1 q1) (gmul r0 s0) (gmul r0 s1) (gmul r1 s0) (gmul r1 s1),
    dot4R p0 p1 q0 q1 r0 r1 s0 s1, dot4I p0 p1 q0 q1 r0 r1 s0 s1]
  have e5 : M (A (A (A (A ratR.zero (gnorm2 (gmul p0 q0))) (gnorm2 (gmul p0 q1))) (gnorm2 (gmul p1 q0))) (gnorm2 (gmul p1 q1))) (A (A (A (A ratR.zero (gnorm2 (gmul r0 s0))) (gnorm2 (gmul r0 s1))) (gnorm2 (gmul r1 s0))) (gnorm2 (gmul r1 s1))) = M (M (A (A ratR.zero (gnorm2 p0)) (gnorm2 p1)) (A (A ratR.zero (gnorm2 r0)) (gnorm2 r1))) (M (A (A ratR.zero (gnorm2 q0)) (gnorm2 q1)) (A (A ratR.zero (gnorm2 s0)) (gnorm2 s1))) := by
    rw [SegreP.gnorm2_mul p0 q0, SegreP.gnorm2_mul p0 q1, SegreP.gnorm2_mul p1 q0, SegreP.gnorm2_mul p1 q1,
      SegreP.gnorm2_mul r0 s0, SegreP.gnorm2_mul r0 s1, SegreP.gnorm2_mul r1 s0, SegreP.gnorm2_mul r1 s1]
    generalize gnorm2 p0 = a0
    generalize gnorm2 p1 = a1
    generalize gnorm2 q0 = b0
    generalize gnorm2 q1 = b1
    generalize gnorm2 r0 = c0
    generalize gnorm2 r1 = c1
    generalize gnorm2 s0 = d0
    generalize gnorm2 s1 = d1
    lib_ring
  rw [e5, lag2n p0 p1 r0 r1, lag2n q0 q1 s0 s1]
  have hu : ratPos.nn (gnorm2 (gsub (gmul p0 r1) (gmul p1 r0))) := ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)
  have hv : ratPos.nn (gnorm2 (gsub (gmul q0 s1) (gmul q1 s0))) := ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)
  revert k1 k2 hu hv
  generalize (A (dotR p0 r0) (dotR p1 r1)) = a
  generalize (A (dotI p0 r0) (dotI p1 r1)) = b
  generalize (A (dotR q0 s0) (dotR q1 s1)) = c
  generalize (A (dotI q0 s0) (dotI q1 s1)) = d
  generalize (gnorm2 (gsub (gmul p0 r1) (gmul p1 r0))) = u
  generalize (gnorm2 (gsub (gmul q0 s1) (gmul q1 s0))) = v
  intro k1 k2 hu hv
  have hX : ratPos.nn (A (A (M a a) (M b b)) u) := ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)) hu
  have hY : ratPos.nn (A (A (M c c) (M d d)) v) := ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)) hv
  have hE : ratPos.nn (M (M e1 e2) (M (A (A (M a a) (M b b)) u) (A (A (M c c) (M d d)) v))) :=
    ratPos.nn_mul _ _ (ratPos.nn_mul _ _ he1 he2) (ratPos.nn_mul _ _ hX hY)
  have hU : ratPos.nn (M u v) := ratPos.nn_mul _ _ hu hv
  have key : ratPos.nn (A (A (A (M (A (M (M e1 e1) (A (A (M a a) (M b b)) u)) (N (M (A ratR.one ratR.one) u))) (A (A (M c c) (M d d)) v))
      (M (A (M (M e2 e2) (A (A (M c c) (M d d)) v)) (N (M (A ratR.one ratR.one) v))) (A (A (M a a) (M b b)) u)))
      (A (M (M e1 e2) (M (A (A (M a a) (M b b)) u) (A (A (M c c) (M d d)) v))) (M (M e1 e2) (M (A (A (M a a) (M b b)) u) (A (A (M c c) (M d d)) v)))))
      (A (M u v) (M u v))) :=
  ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_mul _ _ k1 hY) (ratPos.nn_mul _ _ k2 hX))
      (ratPos.nn_add _ _ hE hE)) (ratPos.nn_add _ _ hU hU)
  refine PpLip.nn_eq ?_ key
  lib_ring

/-- **The angle of Segre points: AngleLe p r e1 and AngleLe q s e2 give AngleLe (p (x) q) (r (x) s) (e1 + e2).** -/
theorem seg_angle (p0 p1 q0 q1 r0 r1 s0 s1 : CR) (e1 e2 : Q) (he1 : ratPos.nn e1) (he2 : ratPos.nn e2)
    (h1 : AngleLe [p0, p1] [r0, r1] e1) (h2 : AngleLe [q0, q1] [s0, s1] e2) :
    AngleLe (SegreP.segre p0 p1 q0 q1) (SegreP.segre r0 r1 s0 s1) (addQ e1 e2) := fun η hη => by
  have hh : PosQ (M Bisect.c2 η) := UpPick.pos_mul2 _ _ CoefClose.c2_pos hη
  have hhn : ratPos.nn (M Bisect.c2 η) := TriangPt0.nn_of_pos _ hh
  obtain ⟨N1, k1⟩ := h1 _ hh
  obtain ⟨N2, k2⟩ := h2 _ hh
  refine ⟨N1 + N2, fun n hn => ?_⟩
  have c := seg_angN2 (p0 n) (p1 n) (q0 n) (q1 n) (r0 n) (r1 n) (s0 n) (s1 n)
    (addQ e1 (M Bisect.c2 η)) (addQ e2 (M Bisect.c2 η)) (ratPos.nn_add _ _ he1 hhn) (ratPos.nn_add _ _ he2 hhn)
    (k1 n (LibCauchy.le_l hn)) (k2 n (LibCauchy.le_r hn))
  have ee : A (A e1 (M Bisect.c2 η)) (A e2 (M Bisect.c2 η)) = A (A e1 e2) (A (M Bisect.c2 η) (M Bisect.c2 η)) := by
    generalize M Bisect.c2 η = h
    lib_ring
  have hs : A (M Bisect.c2 η) (M Bisect.c2 η) = η := CoefClose.half_sum η
  have ee2 : addQ (addQ e1 (M Bisect.c2 η)) (addQ e2 (M Bisect.c2 η)) = addQ (addQ e1 e2) η := by
    show A (A e1 (M Bisect.c2 η)) (A e2 (M Bisect.c2 η)) = A (A e1 e2) η
    rw [ee, hs]
  rw [ee2] at c
  exact c

end SegAngle

#print axioms SegAngle.lag2
#print axioms SegAngle.lag2n
#print axioms SegAngle.lag4
#print axioms SegAngle.dot4R
#print axioms SegAngle.dot4I
#print axioms SegAngle.seg_angN2
#print axioms SegAngle.seg_angle
