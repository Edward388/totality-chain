/-
  lib/Sym3Tab11a.lean — T46 shared library (G2297, for agent1 Sym³): the symmetric cube of 11a at good primes.
    sym3_roots   for Frobenius roots α, β (any commutative ring, here ℤ): α³ + α²β + αβ² + β³ = s³ − 2ps, s = α + β, p = αβ
    sym3_tab     a_p(Sym³) = a_p³ − 2p·a_p with a_p = p + 1 − #E(𝔽_p) (lib/Quat11Points.pts), p ∈ {2, 3, 5, 7, 13, 17, 19, 23, 29}:
                 0, 5, −9, 20, −40, 60, 0, 45, 0
    sym3_bound   (a_p(Sym³))² ≤ 16p³ (the Ramanujan bound |a_p(Sym³)| ≤ 4p^{3/2}) for the same p
  Lean 4 core only, no axioms.
-/
import lib.Quat11Points
import lib.IntRing

namespace LibSym3Tab11a
open LibInt LibQuat11Points

theorem sym3_roots (α β : Int) :
    α * α * α + α * α * β + α * β * β + β * β * β = (α + β) * (α + β) * (α + β) - 2 * (α * β) * (α + β) := by
  lib_int

def ap (p : Nat) : Int := (p : Int) + 1 - ((pts p : Nat) : Int)

def s3 (p : Nat) : Int := ap p * ap p * ap p - 2 * (p : Int) * ap p

def good : List Nat := [2, 3, 5, 7, 13, 17, 19, 23, 29]

theorem sym3_tab : good.map s3 = [0, 5, -9, 20, -40, 60, 0, 45, 0] := by decide +kernel

theorem sym3_bound : good.all (fun p => decide (s3 p * s3 p ≤ 16 * ((p : Int) * p * p))) = true := by decide +kernel

end LibSym3Tab11a

#print axioms LibSym3Tab11a.sym3_roots
#print axioms LibSym3Tab11a.sym3_tab
#print axioms LibSym3Tab11a.sym3_bound
