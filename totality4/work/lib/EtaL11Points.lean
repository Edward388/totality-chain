/-
  lib/EtaL11Points.lean — T46 shared library (G2077, for agent1 G4 (b2)): numerical modularity of 11a up to 60.
  For every prime p ≤ 59, p ≠ 11, the trace p − #E_aff(𝔽_p) of y² + y = x³ − x² − 10x − 20 (LibWeierPtsZ, point counts by
  the kernel) equals the coefficient a_p of η(z)²η(11z)² (LibEtaL11Hecke60.cs, cs = a_{n+1}).
    modular59    the 16 equalities, by decide +kernel
  Lean 4 core only, no axioms.
-/
import lib.EtaL11Hecke60
import lib.WeierPtsZ

namespace LibEtaL11Points
open LibConvList LibWeierPtsZ LibEtaL11Hecke60

theorem modular59 : decide (
    trace curve11a 2 = nthD cs 1 ∧
    trace curve11a 3 = nthD cs 2 ∧
    trace curve11a 5 = nthD cs 4 ∧
    trace curve11a 7 = nthD cs 6 ∧
    trace curve11a 13 = nthD cs 12 ∧
    trace curve11a 17 = nthD cs 16 ∧
    trace curve11a 19 = nthD cs 18 ∧
    trace curve11a 23 = nthD cs 22 ∧
    trace curve11a 29 = nthD cs 28 ∧
    trace curve11a 31 = nthD cs 30 ∧
    trace curve11a 37 = nthD cs 36 ∧
    trace curve11a 41 = nthD cs 40 ∧
    trace curve11a 43 = nthD cs 42 ∧
    trace curve11a 47 = nthD cs 46 ∧
    trace curve11a 53 = nthD cs 52 ∧
    trace curve11a 59 = nthD cs 58) = true := by decide +kernel

end LibEtaL11Points

#print axioms LibEtaL11Points.modular59
