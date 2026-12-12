/-
  lib/EtaCurvesW.lean — T46 shared library (G2086e): the original Weierstrass models, in the theory's own predicate
  LibWeierChord.onW over ℤ/p (p = 2m + 3).  For 11a (p < 60) and 14a, 15a, 20a, 24a, 27a, 32a (p < 40), odd primes p ∤ N:
      #{(x, y) ∈ 𝔽_p² : onW a₁ a₂ a₃ a₄ a₆ x y} = p − a_p,   a_p the eta coefficient       (kernel)
    nW m a…      Σ_{x ∈ allZN} #{y ∈ allZN : onW x y}  (Nat)
  Lean 4 core only, no axioms.
-/
import lib.EtaCurves40
import lib.EtaL11Hecke60
import lib.WeierCount
import lib.FFInst

namespace LibEtaCurvesW
open DetChain LibRing LibSum LibSemi LibMod LibZp LibEulerCrit LibLegSum LibWeierChord LibWeierCount

/-- affine points of the Weierstrass model over ℤ/(2m+3) -/
def nW (m : Nat) (a1 a2 a3 a4 a6 : ZN (k m)) : Nat :=
  sum natS (fun x => (LibDist.filt (fun y => decide (onW (znR (k m)) a1 a2 a3 a4 a6 x y)) (allZN m)).length) (allZN m)

end LibEtaCurvesW

namespace LibEtaCurvesW.C11a
open DetChain LibRing LibMod LibZp LibEulerCrit LibLegSum LibConvList LibEtaCurvesW

set_option maxRecDepth 100000
theorem count_3 : decide (Int.ofNat (nW 0 (castZ (znR (k 0)) (0)) (castZ (znR (k 0)) (-1)) (castZ (znR (k 0)) (1)) (castZ (znR (k 0)) (-10)) (castZ (znR (k 0)) (-20))) = 3 - nthD LibEtaL11Hecke60.cs 2) = true := by decide +kernel

theorem count_5 : decide (Int.ofNat (nW 1 (castZ (znR (k 1)) (0)) (castZ (znR (k 1)) (-1)) (castZ (znR (k 1)) (1)) (castZ (znR (k 1)) (-10)) (castZ (znR (k 1)) (-20))) = 5 - nthD LibEtaL11Hecke60.cs 4) = true := by decide +kernel

theorem count_7 : decide (Int.ofNat (nW 2 (castZ (znR (k 2)) (0)) (castZ (znR (k 2)) (-1)) (castZ (znR (k 2)) (1)) (castZ (znR (k 2)) (-10)) (castZ (znR (k 2)) (-20))) = 7 - nthD LibEtaL11Hecke60.cs 6) = true := by decide +kernel

theorem count_13 : decide (Int.ofNat (nW 5 (castZ (znR (k 5)) (0)) (castZ (znR (k 5)) (-1)) (castZ (znR (k 5)) (1)) (castZ (znR (k 5)) (-10)) (castZ (znR (k 5)) (-20))) = 13 - nthD LibEtaL11Hecke60.cs 12) = true := by decide +kernel

theorem count_17 : decide (Int.ofNat (nW 7 (castZ (znR (k 7)) (0)) (castZ (znR (k 7)) (-1)) (castZ (znR (k 7)) (1)) (castZ (znR (k 7)) (-10)) (castZ (znR (k 7)) (-20))) = 17 - nthD LibEtaL11Hecke60.cs 16) = true := by decide +kernel

theorem count_19 : decide (Int.ofNat (nW 8 (castZ (znR (k 8)) (0)) (castZ (znR (k 8)) (-1)) (castZ (znR (k 8)) (1)) (castZ (znR (k 8)) (-10)) (castZ (znR (k 8)) (-20))) = 19 - nthD LibEtaL11Hecke60.cs 18) = true := by decide +kernel

theorem count_23 : decide (Int.ofNat (nW 10 (castZ (znR (k 10)) (0)) (castZ (znR (k 10)) (-1)) (castZ (znR (k 10)) (1)) (castZ (znR (k 10)) (-10)) (castZ (znR (k 10)) (-20))) = 23 - nthD LibEtaL11Hecke60.cs 22) = true := by decide +kernel

theorem count_29 : decide (Int.ofNat (nW 13 (castZ (znR (k 13)) (0)) (castZ (znR (k 13)) (-1)) (castZ (znR (k 13)) (1)) (castZ (znR (k 13)) (-10)) (castZ (znR (k 13)) (-20))) = 29 - nthD LibEtaL11Hecke60.cs 28) = true := by decide +kernel

theorem count_31 : decide (Int.ofNat (nW 14 (castZ (znR (k 14)) (0)) (castZ (znR (k 14)) (-1)) (castZ (znR (k 14)) (1)) (castZ (znR (k 14)) (-10)) (castZ (znR (k 14)) (-20))) = 31 - nthD LibEtaL11Hecke60.cs 30) = true := by decide +kernel

theorem count_37 : decide (Int.ofNat (nW 17 (castZ (znR (k 17)) (0)) (castZ (znR (k 17)) (-1)) (castZ (znR (k 17)) (1)) (castZ (znR (k 17)) (-10)) (castZ (znR (k 17)) (-20))) = 37 - nthD LibEtaL11Hecke60.cs 36) = true := by decide +kernel

theorem count_41 : decide (Int.ofNat (nW 19 (castZ (znR (k 19)) (0)) (castZ (znR (k 19)) (-1)) (castZ (znR (k 19)) (1)) (castZ (znR (k 19)) (-10)) (castZ (znR (k 19)) (-20))) = 41 - nthD LibEtaL11Hecke60.cs 40) = true := by decide +kernel

theorem count_43 : decide (Int.ofNat (nW 20 (castZ (znR (k 20)) (0)) (castZ (znR (k 20)) (-1)) (castZ (znR (k 20)) (1)) (castZ (znR (k 20)) (-10)) (castZ (znR (k 20)) (-20))) = 43 - nthD LibEtaL11Hecke60.cs 42) = true := by decide +kernel

theorem count_47 : decide (Int.ofNat (nW 22 (castZ (znR (k 22)) (0)) (castZ (znR (k 22)) (-1)) (castZ (znR (k 22)) (1)) (castZ (znR (k 22)) (-10)) (castZ (znR (k 22)) (-20))) = 47 - nthD LibEtaL11Hecke60.cs 46) = true := by decide +kernel

theorem count_53 : decide (Int.ofNat (nW 25 (castZ (znR (k 25)) (0)) (castZ (znR (k 25)) (-1)) (castZ (znR (k 25)) (1)) (castZ (znR (k 25)) (-10)) (castZ (znR (k 25)) (-20))) = 53 - nthD LibEtaL11Hecke60.cs 52) = true := by decide +kernel

theorem count_59 : decide (Int.ofNat (nW 28 (castZ (znR (k 28)) (0)) (castZ (znR (k 28)) (-1)) (castZ (znR (k 28)) (1)) (castZ (znR (k 28)) (-10)) (castZ (znR (k 28)) (-20))) = 59 - nthD LibEtaL11Hecke60.cs 58) = true := by decide +kernel

end LibEtaCurvesW.C11a

namespace LibEtaCurvesW.C14a
open DetChain LibRing LibMod LibZp LibEulerCrit LibLegSum LibConvList LibEtaCurvesW

set_option maxRecDepth 100000
theorem count_3 : decide (Int.ofNat (nW 0 (castZ (znR (k 0)) (1)) (castZ (znR (k 0)) (0)) (castZ (znR (k 0)) (1)) (castZ (znR (k 0)) (4)) (castZ (znR (k 0)) (-6))) = 3 - nthD LibEtaCurves40.C14a.cs 2) = true := by decide +kernel

theorem count_5 : decide (Int.ofNat (nW 1 (castZ (znR (k 1)) (1)) (castZ (znR (k 1)) (0)) (castZ (znR (k 1)) (1)) (castZ (znR (k 1)) (4)) (castZ (znR (k 1)) (-6))) = 5 - nthD LibEtaCurves40.C14a.cs 4) = true := by decide +kernel

theorem count_11 : decide (Int.ofNat (nW 4 (castZ (znR (k 4)) (1)) (castZ (znR (k 4)) (0)) (castZ (znR (k 4)) (1)) (castZ (znR (k 4)) (4)) (castZ (znR (k 4)) (-6))) = 11 - nthD LibEtaCurves40.C14a.cs 10) = true := by decide +kernel

theorem count_13 : decide (Int.ofNat (nW 5 (castZ (znR (k 5)) (1)) (castZ (znR (k 5)) (0)) (castZ (znR (k 5)) (1)) (castZ (znR (k 5)) (4)) (castZ (znR (k 5)) (-6))) = 13 - nthD LibEtaCurves40.C14a.cs 12) = true := by decide +kernel

theorem count_17 : decide (Int.ofNat (nW 7 (castZ (znR (k 7)) (1)) (castZ (znR (k 7)) (0)) (castZ (znR (k 7)) (1)) (castZ (znR (k 7)) (4)) (castZ (znR (k 7)) (-6))) = 17 - nthD LibEtaCurves40.C14a.cs 16) = true := by decide +kernel

theorem count_19 : decide (Int.ofNat (nW 8 (castZ (znR (k 8)) (1)) (castZ (znR (k 8)) (0)) (castZ (znR (k 8)) (1)) (castZ (znR (k 8)) (4)) (castZ (znR (k 8)) (-6))) = 19 - nthD LibEtaCurves40.C14a.cs 18) = true := by decide +kernel

theorem count_23 : decide (Int.ofNat (nW 10 (castZ (znR (k 10)) (1)) (castZ (znR (k 10)) (0)) (castZ (znR (k 10)) (1)) (castZ (znR (k 10)) (4)) (castZ (znR (k 10)) (-6))) = 23 - nthD LibEtaCurves40.C14a.cs 22) = true := by decide +kernel

theorem count_29 : decide (Int.ofNat (nW 13 (castZ (znR (k 13)) (1)) (castZ (znR (k 13)) (0)) (castZ (znR (k 13)) (1)) (castZ (znR (k 13)) (4)) (castZ (znR (k 13)) (-6))) = 29 - nthD LibEtaCurves40.C14a.cs 28) = true := by decide +kernel

theorem count_31 : decide (Int.ofNat (nW 14 (castZ (znR (k 14)) (1)) (castZ (znR (k 14)) (0)) (castZ (znR (k 14)) (1)) (castZ (znR (k 14)) (4)) (castZ (znR (k 14)) (-6))) = 31 - nthD LibEtaCurves40.C14a.cs 30) = true := by decide +kernel

theorem count_37 : decide (Int.ofNat (nW 17 (castZ (znR (k 17)) (1)) (castZ (znR (k 17)) (0)) (castZ (znR (k 17)) (1)) (castZ (znR (k 17)) (4)) (castZ (znR (k 17)) (-6))) = 37 - nthD LibEtaCurves40.C14a.cs 36) = true := by decide +kernel

end LibEtaCurvesW.C14a

namespace LibEtaCurvesW.C15a
open DetChain LibRing LibMod LibZp LibEulerCrit LibLegSum LibConvList LibEtaCurvesW

set_option maxRecDepth 100000
theorem count_7 : decide (Int.ofNat (nW 2 (castZ (znR (k 2)) (1)) (castZ (znR (k 2)) (1)) (castZ (znR (k 2)) (1)) (castZ (znR (k 2)) (-10)) (castZ (znR (k 2)) (-10))) = 7 - nthD LibEtaCurves40.C15a.cs 6) = true := by decide +kernel

theorem count_11 : decide (Int.ofNat (nW 4 (castZ (znR (k 4)) (1)) (castZ (znR (k 4)) (1)) (castZ (znR (k 4)) (1)) (castZ (znR (k 4)) (-10)) (castZ (znR (k 4)) (-10))) = 11 - nthD LibEtaCurves40.C15a.cs 10) = true := by decide +kernel

theorem count_13 : decide (Int.ofNat (nW 5 (castZ (znR (k 5)) (1)) (castZ (znR (k 5)) (1)) (castZ (znR (k 5)) (1)) (castZ (znR (k 5)) (-10)) (castZ (znR (k 5)) (-10))) = 13 - nthD LibEtaCurves40.C15a.cs 12) = true := by decide +kernel

theorem count_17 : decide (Int.ofNat (nW 7 (castZ (znR (k 7)) (1)) (castZ (znR (k 7)) (1)) (castZ (znR (k 7)) (1)) (castZ (znR (k 7)) (-10)) (castZ (znR (k 7)) (-10))) = 17 - nthD LibEtaCurves40.C15a.cs 16) = true := by decide +kernel

theorem count_19 : decide (Int.ofNat (nW 8 (castZ (znR (k 8)) (1)) (castZ (znR (k 8)) (1)) (castZ (znR (k 8)) (1)) (castZ (znR (k 8)) (-10)) (castZ (znR (k 8)) (-10))) = 19 - nthD LibEtaCurves40.C15a.cs 18) = true := by decide +kernel

theorem count_23 : decide (Int.ofNat (nW 10 (castZ (znR (k 10)) (1)) (castZ (znR (k 10)) (1)) (castZ (znR (k 10)) (1)) (castZ (znR (k 10)) (-10)) (castZ (znR (k 10)) (-10))) = 23 - nthD LibEtaCurves40.C15a.cs 22) = true := by decide +kernel

theorem count_29 : decide (Int.ofNat (nW 13 (castZ (znR (k 13)) (1)) (castZ (znR (k 13)) (1)) (castZ (znR (k 13)) (1)) (castZ (znR (k 13)) (-10)) (castZ (znR (k 13)) (-10))) = 29 - nthD LibEtaCurves40.C15a.cs 28) = true := by decide +kernel

theorem count_31 : decide (Int.ofNat (nW 14 (castZ (znR (k 14)) (1)) (castZ (znR (k 14)) (1)) (castZ (znR (k 14)) (1)) (castZ (znR (k 14)) (-10)) (castZ (znR (k 14)) (-10))) = 31 - nthD LibEtaCurves40.C15a.cs 30) = true := by decide +kernel

theorem count_37 : decide (Int.ofNat (nW 17 (castZ (znR (k 17)) (1)) (castZ (znR (k 17)) (1)) (castZ (znR (k 17)) (1)) (castZ (znR (k 17)) (-10)) (castZ (znR (k 17)) (-10))) = 37 - nthD LibEtaCurves40.C15a.cs 36) = true := by decide +kernel

end LibEtaCurvesW.C15a

namespace LibEtaCurvesW.C20a
open DetChain LibRing LibMod LibZp LibEulerCrit LibLegSum LibConvList LibEtaCurvesW

set_option maxRecDepth 100000
theorem count_3 : decide (Int.ofNat (nW 0 (castZ (znR (k 0)) (0)) (castZ (znR (k 0)) (1)) (castZ (znR (k 0)) (0)) (castZ (znR (k 0)) (4)) (castZ (znR (k 0)) (4))) = 3 - nthD LibEtaCurves40.C20a.cs 2) = true := by decide +kernel

theorem count_7 : decide (Int.ofNat (nW 2 (castZ (znR (k 2)) (0)) (castZ (znR (k 2)) (1)) (castZ (znR (k 2)) (0)) (castZ (znR (k 2)) (4)) (castZ (znR (k 2)) (4))) = 7 - nthD LibEtaCurves40.C20a.cs 6) = true := by decide +kernel

theorem count_11 : decide (Int.ofNat (nW 4 (castZ (znR (k 4)) (0)) (castZ (znR (k 4)) (1)) (castZ (znR (k 4)) (0)) (castZ (znR (k 4)) (4)) (castZ (znR (k 4)) (4))) = 11 - nthD LibEtaCurves40.C20a.cs 10) = true := by decide +kernel

theorem count_13 : decide (Int.ofNat (nW 5 (castZ (znR (k 5)) (0)) (castZ (znR (k 5)) (1)) (castZ (znR (k 5)) (0)) (castZ (znR (k 5)) (4)) (castZ (znR (k 5)) (4))) = 13 - nthD LibEtaCurves40.C20a.cs 12) = true := by decide +kernel

theorem count_17 : decide (Int.ofNat (nW 7 (castZ (znR (k 7)) (0)) (castZ (znR (k 7)) (1)) (castZ (znR (k 7)) (0)) (castZ (znR (k 7)) (4)) (castZ (znR (k 7)) (4))) = 17 - nthD LibEtaCurves40.C20a.cs 16) = true := by decide +kernel

theorem count_19 : decide (Int.ofNat (nW 8 (castZ (znR (k 8)) (0)) (castZ (znR (k 8)) (1)) (castZ (znR (k 8)) (0)) (castZ (znR (k 8)) (4)) (castZ (znR (k 8)) (4))) = 19 - nthD LibEtaCurves40.C20a.cs 18) = true := by decide +kernel

theorem count_23 : decide (Int.ofNat (nW 10 (castZ (znR (k 10)) (0)) (castZ (znR (k 10)) (1)) (castZ (znR (k 10)) (0)) (castZ (znR (k 10)) (4)) (castZ (znR (k 10)) (4))) = 23 - nthD LibEtaCurves40.C20a.cs 22) = true := by decide +kernel

theorem count_29 : decide (Int.ofNat (nW 13 (castZ (znR (k 13)) (0)) (castZ (znR (k 13)) (1)) (castZ (znR (k 13)) (0)) (castZ (znR (k 13)) (4)) (castZ (znR (k 13)) (4))) = 29 - nthD LibEtaCurves40.C20a.cs 28) = true := by decide +kernel

theorem count_31 : decide (Int.ofNat (nW 14 (castZ (znR (k 14)) (0)) (castZ (znR (k 14)) (1)) (castZ (znR (k 14)) (0)) (castZ (znR (k 14)) (4)) (castZ (znR (k 14)) (4))) = 31 - nthD LibEtaCurves40.C20a.cs 30) = true := by decide +kernel

theorem count_37 : decide (Int.ofNat (nW 17 (castZ (znR (k 17)) (0)) (castZ (znR (k 17)) (1)) (castZ (znR (k 17)) (0)) (castZ (znR (k 17)) (4)) (castZ (znR (k 17)) (4))) = 37 - nthD LibEtaCurves40.C20a.cs 36) = true := by decide +kernel

end LibEtaCurvesW.C20a

namespace LibEtaCurvesW.C24a
open DetChain LibRing LibMod LibZp LibEulerCrit LibLegSum LibConvList LibEtaCurvesW

set_option maxRecDepth 100000
theorem count_5 : decide (Int.ofNat (nW 1 (castZ (znR (k 1)) (0)) (castZ (znR (k 1)) (-1)) (castZ (znR (k 1)) (0)) (castZ (znR (k 1)) (-4)) (castZ (znR (k 1)) (4))) = 5 - nthD LibEtaCurves40.C24a.cs 4) = true := by decide +kernel

theorem count_7 : decide (Int.ofNat (nW 2 (castZ (znR (k 2)) (0)) (castZ (znR (k 2)) (-1)) (castZ (znR (k 2)) (0)) (castZ (znR (k 2)) (-4)) (castZ (znR (k 2)) (4))) = 7 - nthD LibEtaCurves40.C24a.cs 6) = true := by decide +kernel

theorem count_11 : decide (Int.ofNat (nW 4 (castZ (znR (k 4)) (0)) (castZ (znR (k 4)) (-1)) (castZ (znR (k 4)) (0)) (castZ (znR (k 4)) (-4)) (castZ (znR (k 4)) (4))) = 11 - nthD LibEtaCurves40.C24a.cs 10) = true := by decide +kernel

theorem count_13 : decide (Int.ofNat (nW 5 (castZ (znR (k 5)) (0)) (castZ (znR (k 5)) (-1)) (castZ (znR (k 5)) (0)) (castZ (znR (k 5)) (-4)) (castZ (znR (k 5)) (4))) = 13 - nthD LibEtaCurves40.C24a.cs 12) = true := by decide +kernel

theorem count_17 : decide (Int.ofNat (nW 7 (castZ (znR (k 7)) (0)) (castZ (znR (k 7)) (-1)) (castZ (znR (k 7)) (0)) (castZ (znR (k 7)) (-4)) (castZ (znR (k 7)) (4))) = 17 - nthD LibEtaCurves40.C24a.cs 16) = true := by decide +kernel

theorem count_19 : decide (Int.ofNat (nW 8 (castZ (znR (k 8)) (0)) (castZ (znR (k 8)) (-1)) (castZ (znR (k 8)) (0)) (castZ (znR (k 8)) (-4)) (castZ (znR (k 8)) (4))) = 19 - nthD LibEtaCurves40.C24a.cs 18) = true := by decide +kernel

theorem count_23 : decide (Int.ofNat (nW 10 (castZ (znR (k 10)) (0)) (castZ (znR (k 10)) (-1)) (castZ (znR (k 10)) (0)) (castZ (znR (k 10)) (-4)) (castZ (znR (k 10)) (4))) = 23 - nthD LibEtaCurves40.C24a.cs 22) = true := by decide +kernel

theorem count_29 : decide (Int.ofNat (nW 13 (castZ (znR (k 13)) (0)) (castZ (znR (k 13)) (-1)) (castZ (znR (k 13)) (0)) (castZ (znR (k 13)) (-4)) (castZ (znR (k 13)) (4))) = 29 - nthD LibEtaCurves40.C24a.cs 28) = true := by decide +kernel

theorem count_31 : decide (Int.ofNat (nW 14 (castZ (znR (k 14)) (0)) (castZ (znR (k 14)) (-1)) (castZ (znR (k 14)) (0)) (castZ (znR (k 14)) (-4)) (castZ (znR (k 14)) (4))) = 31 - nthD LibEtaCurves40.C24a.cs 30) = true := by decide +kernel

theorem count_37 : decide (Int.ofNat (nW 17 (castZ (znR (k 17)) (0)) (castZ (znR (k 17)) (-1)) (castZ (znR (k 17)) (0)) (castZ (znR (k 17)) (-4)) (castZ (znR (k 17)) (4))) = 37 - nthD LibEtaCurves40.C24a.cs 36) = true := by decide +kernel

end LibEtaCurvesW.C24a

namespace LibEtaCurvesW.C27a
open DetChain LibRing LibMod LibZp LibEulerCrit LibLegSum LibConvList LibEtaCurvesW

set_option maxRecDepth 100000
theorem count_5 : decide (Int.ofNat (nW 1 (castZ (znR (k 1)) (0)) (castZ (znR (k 1)) (0)) (castZ (znR (k 1)) (1)) (castZ (znR (k 1)) (0)) (castZ (znR (k 1)) (-7))) = 5 - nthD LibEtaCurves40.C27a.cs 4) = true := by decide +kernel

theorem count_7 : decide (Int.ofNat (nW 2 (castZ (znR (k 2)) (0)) (castZ (znR (k 2)) (0)) (castZ (znR (k 2)) (1)) (castZ (znR (k 2)) (0)) (castZ (znR (k 2)) (-7))) = 7 - nthD LibEtaCurves40.C27a.cs 6) = true := by decide +kernel

theorem count_11 : decide (Int.ofNat (nW 4 (castZ (znR (k 4)) (0)) (castZ (znR (k 4)) (0)) (castZ (znR (k 4)) (1)) (castZ (znR (k 4)) (0)) (castZ (znR (k 4)) (-7))) = 11 - nthD LibEtaCurves40.C27a.cs 10) = true := by decide +kernel

theorem count_13 : decide (Int.ofNat (nW 5 (castZ (znR (k 5)) (0)) (castZ (znR (k 5)) (0)) (castZ (znR (k 5)) (1)) (castZ (znR (k 5)) (0)) (castZ (znR (k 5)) (-7))) = 13 - nthD LibEtaCurves40.C27a.cs 12) = true := by decide +kernel

theorem count_17 : decide (Int.ofNat (nW 7 (castZ (znR (k 7)) (0)) (castZ (znR (k 7)) (0)) (castZ (znR (k 7)) (1)) (castZ (znR (k 7)) (0)) (castZ (znR (k 7)) (-7))) = 17 - nthD LibEtaCurves40.C27a.cs 16) = true := by decide +kernel

theorem count_19 : decide (Int.ofNat (nW 8 (castZ (znR (k 8)) (0)) (castZ (znR (k 8)) (0)) (castZ (znR (k 8)) (1)) (castZ (znR (k 8)) (0)) (castZ (znR (k 8)) (-7))) = 19 - nthD LibEtaCurves40.C27a.cs 18) = true := by decide +kernel

theorem count_23 : decide (Int.ofNat (nW 10 (castZ (znR (k 10)) (0)) (castZ (znR (k 10)) (0)) (castZ (znR (k 10)) (1)) (castZ (znR (k 10)) (0)) (castZ (znR (k 10)) (-7))) = 23 - nthD LibEtaCurves40.C27a.cs 22) = true := by decide +kernel

theorem count_29 : decide (Int.ofNat (nW 13 (castZ (znR (k 13)) (0)) (castZ (znR (k 13)) (0)) (castZ (znR (k 13)) (1)) (castZ (znR (k 13)) (0)) (castZ (znR (k 13)) (-7))) = 29 - nthD LibEtaCurves40.C27a.cs 28) = true := by decide +kernel

theorem count_31 : decide (Int.ofNat (nW 14 (castZ (znR (k 14)) (0)) (castZ (znR (k 14)) (0)) (castZ (znR (k 14)) (1)) (castZ (znR (k 14)) (0)) (castZ (znR (k 14)) (-7))) = 31 - nthD LibEtaCurves40.C27a.cs 30) = true := by decide +kernel

theorem count_37 : decide (Int.ofNat (nW 17 (castZ (znR (k 17)) (0)) (castZ (znR (k 17)) (0)) (castZ (znR (k 17)) (1)) (castZ (znR (k 17)) (0)) (castZ (znR (k 17)) (-7))) = 37 - nthD LibEtaCurves40.C27a.cs 36) = true := by decide +kernel

end LibEtaCurvesW.C27a

namespace LibEtaCurvesW.C32a
open DetChain LibRing LibMod LibZp LibEulerCrit LibLegSum LibConvList LibEtaCurvesW

set_option maxRecDepth 100000
theorem count_3 : decide (Int.ofNat (nW 0 (castZ (znR (k 0)) (0)) (castZ (znR (k 0)) (0)) (castZ (znR (k 0)) (0)) (castZ (znR (k 0)) (4)) (castZ (znR (k 0)) (0))) = 3 - nthD LibEtaCurves40.C32a.cs 2) = true := by decide +kernel

theorem count_5 : decide (Int.ofNat (nW 1 (castZ (znR (k 1)) (0)) (castZ (znR (k 1)) (0)) (castZ (znR (k 1)) (0)) (castZ (znR (k 1)) (4)) (castZ (znR (k 1)) (0))) = 5 - nthD LibEtaCurves40.C32a.cs 4) = true := by decide +kernel

theorem count_7 : decide (Int.ofNat (nW 2 (castZ (znR (k 2)) (0)) (castZ (znR (k 2)) (0)) (castZ (znR (k 2)) (0)) (castZ (znR (k 2)) (4)) (castZ (znR (k 2)) (0))) = 7 - nthD LibEtaCurves40.C32a.cs 6) = true := by decide +kernel

theorem count_11 : decide (Int.ofNat (nW 4 (castZ (znR (k 4)) (0)) (castZ (znR (k 4)) (0)) (castZ (znR (k 4)) (0)) (castZ (znR (k 4)) (4)) (castZ (znR (k 4)) (0))) = 11 - nthD LibEtaCurves40.C32a.cs 10) = true := by decide +kernel

theorem count_13 : decide (Int.ofNat (nW 5 (castZ (znR (k 5)) (0)) (castZ (znR (k 5)) (0)) (castZ (znR (k 5)) (0)) (castZ (znR (k 5)) (4)) (castZ (znR (k 5)) (0))) = 13 - nthD LibEtaCurves40.C32a.cs 12) = true := by decide +kernel

theorem count_17 : decide (Int.ofNat (nW 7 (castZ (znR (k 7)) (0)) (castZ (znR (k 7)) (0)) (castZ (znR (k 7)) (0)) (castZ (znR (k 7)) (4)) (castZ (znR (k 7)) (0))) = 17 - nthD LibEtaCurves40.C32a.cs 16) = true := by decide +kernel

theorem count_19 : decide (Int.ofNat (nW 8 (castZ (znR (k 8)) (0)) (castZ (znR (k 8)) (0)) (castZ (znR (k 8)) (0)) (castZ (znR (k 8)) (4)) (castZ (znR (k 8)) (0))) = 19 - nthD LibEtaCurves40.C32a.cs 18) = true := by decide +kernel

theorem count_23 : decide (Int.ofNat (nW 10 (castZ (znR (k 10)) (0)) (castZ (znR (k 10)) (0)) (castZ (znR (k 10)) (0)) (castZ (znR (k 10)) (4)) (castZ (znR (k 10)) (0))) = 23 - nthD LibEtaCurves40.C32a.cs 22) = true := by decide +kernel

theorem count_29 : decide (Int.ofNat (nW 13 (castZ (znR (k 13)) (0)) (castZ (znR (k 13)) (0)) (castZ (znR (k 13)) (0)) (castZ (znR (k 13)) (4)) (castZ (znR (k 13)) (0))) = 29 - nthD LibEtaCurves40.C32a.cs 28) = true := by decide +kernel

theorem count_31 : decide (Int.ofNat (nW 14 (castZ (znR (k 14)) (0)) (castZ (znR (k 14)) (0)) (castZ (znR (k 14)) (0)) (castZ (znR (k 14)) (4)) (castZ (znR (k 14)) (0))) = 31 - nthD LibEtaCurves40.C32a.cs 30) = true := by decide +kernel

theorem count_37 : decide (Int.ofNat (nW 17 (castZ (znR (k 17)) (0)) (castZ (znR (k 17)) (0)) (castZ (znR (k 17)) (0)) (castZ (znR (k 17)) (4)) (castZ (znR (k 17)) (0))) = 37 - nthD LibEtaCurves40.C32a.cs 36) = true := by decide +kernel

end LibEtaCurvesW.C32a

#print axioms LibEtaCurvesW.C11a.count_3
#print axioms LibEtaCurvesW.C11a.count_5
#print axioms LibEtaCurvesW.C11a.count_7
#print axioms LibEtaCurvesW.C11a.count_13
#print axioms LibEtaCurvesW.C11a.count_17
#print axioms LibEtaCurvesW.C11a.count_19
#print axioms LibEtaCurvesW.C11a.count_23
#print axioms LibEtaCurvesW.C11a.count_29
#print axioms LibEtaCurvesW.C11a.count_31
#print axioms LibEtaCurvesW.C11a.count_37
#print axioms LibEtaCurvesW.C11a.count_41
#print axioms LibEtaCurvesW.C11a.count_43
#print axioms LibEtaCurvesW.C11a.count_47
#print axioms LibEtaCurvesW.C11a.count_53
#print axioms LibEtaCurvesW.C11a.count_59
#print axioms LibEtaCurvesW.C14a.count_3
#print axioms LibEtaCurvesW.C14a.count_5
#print axioms LibEtaCurvesW.C14a.count_11
#print axioms LibEtaCurvesW.C14a.count_13
#print axioms LibEtaCurvesW.C14a.count_17
#print axioms LibEtaCurvesW.C14a.count_19
#print axioms LibEtaCurvesW.C14a.count_23
#print axioms LibEtaCurvesW.C14a.count_29
#print axioms LibEtaCurvesW.C14a.count_31
#print axioms LibEtaCurvesW.C14a.count_37
#print axioms LibEtaCurvesW.C15a.count_7
#print axioms LibEtaCurvesW.C15a.count_11
#print axioms LibEtaCurvesW.C15a.count_13
#print axioms LibEtaCurvesW.C15a.count_17
#print axioms LibEtaCurvesW.C15a.count_19
#print axioms LibEtaCurvesW.C15a.count_23
#print axioms LibEtaCurvesW.C15a.count_29
#print axioms LibEtaCurvesW.C15a.count_31
#print axioms LibEtaCurvesW.C15a.count_37
#print axioms LibEtaCurvesW.C20a.count_3
#print axioms LibEtaCurvesW.C20a.count_7
#print axioms LibEtaCurvesW.C20a.count_11
#print axioms LibEtaCurvesW.C20a.count_13
#print axioms LibEtaCurvesW.C20a.count_17
#print axioms LibEtaCurvesW.C20a.count_19
#print axioms LibEtaCurvesW.C20a.count_23
#print axioms LibEtaCurvesW.C20a.count_29
#print axioms LibEtaCurvesW.C20a.count_31
#print axioms LibEtaCurvesW.C20a.count_37
#print axioms LibEtaCurvesW.C24a.count_5
#print axioms LibEtaCurvesW.C24a.count_7
#print axioms LibEtaCurvesW.C24a.count_11
#print axioms LibEtaCurvesW.C24a.count_13
#print axioms LibEtaCurvesW.C24a.count_17
#print axioms LibEtaCurvesW.C24a.count_19
#print axioms LibEtaCurvesW.C24a.count_23
#print axioms LibEtaCurvesW.C24a.count_29
#print axioms LibEtaCurvesW.C24a.count_31
#print axioms LibEtaCurvesW.C24a.count_37
#print axioms LibEtaCurvesW.C27a.count_5
#print axioms LibEtaCurvesW.C27a.count_7
#print axioms LibEtaCurvesW.C27a.count_11
#print axioms LibEtaCurvesW.C27a.count_13
#print axioms LibEtaCurvesW.C27a.count_17
#print axioms LibEtaCurvesW.C27a.count_19
#print axioms LibEtaCurvesW.C27a.count_23
#print axioms LibEtaCurvesW.C27a.count_29
#print axioms LibEtaCurvesW.C27a.count_31
#print axioms LibEtaCurvesW.C27a.count_37
#print axioms LibEtaCurvesW.C32a.count_3
#print axioms LibEtaCurvesW.C32a.count_5
#print axioms LibEtaCurvesW.C32a.count_7
#print axioms LibEtaCurvesW.C32a.count_11
#print axioms LibEtaCurvesW.C32a.count_13
#print axioms LibEtaCurvesW.C32a.count_17
#print axioms LibEtaCurvesW.C32a.count_19
#print axioms LibEtaCurvesW.C32a.count_23
#print axioms LibEtaCurvesW.C32a.count_29
#print axioms LibEtaCurvesW.C32a.count_31
#print axioms LibEtaCurvesW.C32a.count_37
