/-
  lib/EtaCurvesZp2.lean — T46 shared library (G2086d): curves with a₁ or a₃ ≠ 0 (11a, 14a, 15a, 27a), in the completed-square
  model u² = 4(x³ + a₂x² + a₄x + a₆) + (a₁x + a₃)² (u = 2y + a₁x + a₃, same count for odd p).  For odd primes p ∤ N
  (p < 60 for 11a, p < 40 otherwise) the kernel checks #{(x, u) ∈ 𝔽_p² : u² = g(x)} = p − a_p with a_p the eta coefficient;
  with LibEtaCurvesZp.chi_of_count this gives a_p = −Σ_x χ(g(x)).  Lean 4 core only, no axioms.
-/
import lib.EtaCurvesZp
import lib.EtaL11Hecke60

namespace LibEtaCurvesZp2.C11a
open DetChain LibRing LibSum LibSemi LibMod LibZp LibEulerCrit LibLegSum LibQuadCharFF LibConvList

/-- u² = g(x) = 4x³ + -4x² + -40x + -79: the 11a model [0, -1, 1, -10, -20] with u = 2y + a₁x + a₃ -/
def g (m : Nat) (x : ZN (k m)) : ZN (k m) :=
  (znR (k m)).add ((znR (k m)).add ((znR (k m)).add ((znR (k m)).mul (castZ (znR (k m)) (4)) (pw (znR (k m)) x 3)) ((znR (k m)).mul (castZ (znR (k m)) (-4)) (pw (znR (k m)) x 2)))
    ((znR (k m)).mul (castZ (znR (k m)) (-40)) x)) (castZ (znR (k m)) (-79))

set_option maxRecDepth 100000
theorem count_3 : decide (Int.ofNat (sum natS (fun x => cntSq (znR (k 0)) (allZN 0) (g 0 x)) (allZN 0))
    = 3 - nthD LibEtaL11Hecke60.cs 2) = true := by decide +kernel

theorem count_5 : decide (Int.ofNat (sum natS (fun x => cntSq (znR (k 1)) (allZN 1) (g 1 x)) (allZN 1))
    = 5 - nthD LibEtaL11Hecke60.cs 4) = true := by decide +kernel

theorem count_7 : decide (Int.ofNat (sum natS (fun x => cntSq (znR (k 2)) (allZN 2) (g 2 x)) (allZN 2))
    = 7 - nthD LibEtaL11Hecke60.cs 6) = true := by decide +kernel

theorem count_13 : decide (Int.ofNat (sum natS (fun x => cntSq (znR (k 5)) (allZN 5) (g 5 x)) (allZN 5))
    = 13 - nthD LibEtaL11Hecke60.cs 12) = true := by decide +kernel

theorem count_17 : decide (Int.ofNat (sum natS (fun x => cntSq (znR (k 7)) (allZN 7) (g 7 x)) (allZN 7))
    = 17 - nthD LibEtaL11Hecke60.cs 16) = true := by decide +kernel

theorem count_19 : decide (Int.ofNat (sum natS (fun x => cntSq (znR (k 8)) (allZN 8) (g 8 x)) (allZN 8))
    = 19 - nthD LibEtaL11Hecke60.cs 18) = true := by decide +kernel

theorem count_23 : decide (Int.ofNat (sum natS (fun x => cntSq (znR (k 10)) (allZN 10) (g 10 x)) (allZN 10))
    = 23 - nthD LibEtaL11Hecke60.cs 22) = true := by decide +kernel

theorem count_29 : decide (Int.ofNat (sum natS (fun x => cntSq (znR (k 13)) (allZN 13) (g 13 x)) (allZN 13))
    = 29 - nthD LibEtaL11Hecke60.cs 28) = true := by decide +kernel

theorem count_31 : decide (Int.ofNat (sum natS (fun x => cntSq (znR (k 14)) (allZN 14) (g 14 x)) (allZN 14))
    = 31 - nthD LibEtaL11Hecke60.cs 30) = true := by decide +kernel

theorem count_37 : decide (Int.ofNat (sum natS (fun x => cntSq (znR (k 17)) (allZN 17) (g 17 x)) (allZN 17))
    = 37 - nthD LibEtaL11Hecke60.cs 36) = true := by decide +kernel

theorem count_41 : decide (Int.ofNat (sum natS (fun x => cntSq (znR (k 19)) (allZN 19) (g 19 x)) (allZN 19))
    = 41 - nthD LibEtaL11Hecke60.cs 40) = true := by decide +kernel

theorem count_43 : decide (Int.ofNat (sum natS (fun x => cntSq (znR (k 20)) (allZN 20) (g 20 x)) (allZN 20))
    = 43 - nthD LibEtaL11Hecke60.cs 42) = true := by decide +kernel

theorem count_47 : decide (Int.ofNat (sum natS (fun x => cntSq (znR (k 22)) (allZN 22) (g 22 x)) (allZN 22))
    = 47 - nthD LibEtaL11Hecke60.cs 46) = true := by decide +kernel

theorem count_53 : decide (Int.ofNat (sum natS (fun x => cntSq (znR (k 25)) (allZN 25) (g 25 x)) (allZN 25))
    = 53 - nthD LibEtaL11Hecke60.cs 52) = true := by decide +kernel

theorem count_59 : decide (Int.ofNat (sum natS (fun x => cntSq (znR (k 28)) (allZN 28) (g 28 x)) (allZN 28))
    = 59 - nthD LibEtaL11Hecke60.cs 58) = true := by decide +kernel

end LibEtaCurvesZp2.C11a

namespace LibEtaCurvesZp2.C14a
open DetChain LibRing LibSum LibSemi LibMod LibZp LibEulerCrit LibLegSum LibQuadCharFF LibConvList

/-- u² = g(x) = 4x³ + 1x² + 18x + -23: the 14a model [1, 0, 1, 4, -6] with u = 2y + a₁x + a₃ -/
def g (m : Nat) (x : ZN (k m)) : ZN (k m) :=
  (znR (k m)).add ((znR (k m)).add ((znR (k m)).add ((znR (k m)).mul (castZ (znR (k m)) (4)) (pw (znR (k m)) x 3)) ((znR (k m)).mul (castZ (znR (k m)) (1)) (pw (znR (k m)) x 2)))
    ((znR (k m)).mul (castZ (znR (k m)) (18)) x)) (castZ (znR (k m)) (-23))

set_option maxRecDepth 100000
theorem count_3 : decide (Int.ofNat (sum natS (fun x => cntSq (znR (k 0)) (allZN 0) (g 0 x)) (allZN 0))
    = 3 - nthD LibEtaCurves40.C14a.cs 2) = true := by decide +kernel

theorem count_5 : decide (Int.ofNat (sum natS (fun x => cntSq (znR (k 1)) (allZN 1) (g 1 x)) (allZN 1))
    = 5 - nthD LibEtaCurves40.C14a.cs 4) = true := by decide +kernel

theorem count_11 : decide (Int.ofNat (sum natS (fun x => cntSq (znR (k 4)) (allZN 4) (g 4 x)) (allZN 4))
    = 11 - nthD LibEtaCurves40.C14a.cs 10) = true := by decide +kernel

theorem count_13 : decide (Int.ofNat (sum natS (fun x => cntSq (znR (k 5)) (allZN 5) (g 5 x)) (allZN 5))
    = 13 - nthD LibEtaCurves40.C14a.cs 12) = true := by decide +kernel

theorem count_17 : decide (Int.ofNat (sum natS (fun x => cntSq (znR (k 7)) (allZN 7) (g 7 x)) (allZN 7))
    = 17 - nthD LibEtaCurves40.C14a.cs 16) = true := by decide +kernel

theorem count_19 : decide (Int.ofNat (sum natS (fun x => cntSq (znR (k 8)) (allZN 8) (g 8 x)) (allZN 8))
    = 19 - nthD LibEtaCurves40.C14a.cs 18) = true := by decide +kernel

theorem count_23 : decide (Int.ofNat (sum natS (fun x => cntSq (znR (k 10)) (allZN 10) (g 10 x)) (allZN 10))
    = 23 - nthD LibEtaCurves40.C14a.cs 22) = true := by decide +kernel

theorem count_29 : decide (Int.ofNat (sum natS (fun x => cntSq (znR (k 13)) (allZN 13) (g 13 x)) (allZN 13))
    = 29 - nthD LibEtaCurves40.C14a.cs 28) = true := by decide +kernel

theorem count_31 : decide (Int.ofNat (sum natS (fun x => cntSq (znR (k 14)) (allZN 14) (g 14 x)) (allZN 14))
    = 31 - nthD LibEtaCurves40.C14a.cs 30) = true := by decide +kernel

theorem count_37 : decide (Int.ofNat (sum natS (fun x => cntSq (znR (k 17)) (allZN 17) (g 17 x)) (allZN 17))
    = 37 - nthD LibEtaCurves40.C14a.cs 36) = true := by decide +kernel

end LibEtaCurvesZp2.C14a

namespace LibEtaCurvesZp2.C15a
open DetChain LibRing LibSum LibSemi LibMod LibZp LibEulerCrit LibLegSum LibQuadCharFF LibConvList

/-- u² = g(x) = 4x³ + 5x² + -38x + -39: the 15a model [1, 1, 1, -10, -10] with u = 2y + a₁x + a₃ -/
def g (m : Nat) (x : ZN (k m)) : ZN (k m) :=
  (znR (k m)).add ((znR (k m)).add ((znR (k m)).add ((znR (k m)).mul (castZ (znR (k m)) (4)) (pw (znR (k m)) x 3)) ((znR (k m)).mul (castZ (znR (k m)) (5)) (pw (znR (k m)) x 2)))
    ((znR (k m)).mul (castZ (znR (k m)) (-38)) x)) (castZ (znR (k m)) (-39))

set_option maxRecDepth 100000
theorem count_7 : decide (Int.ofNat (sum natS (fun x => cntSq (znR (k 2)) (allZN 2) (g 2 x)) (allZN 2))
    = 7 - nthD LibEtaCurves40.C15a.cs 6) = true := by decide +kernel

theorem count_11 : decide (Int.ofNat (sum natS (fun x => cntSq (znR (k 4)) (allZN 4) (g 4 x)) (allZN 4))
    = 11 - nthD LibEtaCurves40.C15a.cs 10) = true := by decide +kernel

theorem count_13 : decide (Int.ofNat (sum natS (fun x => cntSq (znR (k 5)) (allZN 5) (g 5 x)) (allZN 5))
    = 13 - nthD LibEtaCurves40.C15a.cs 12) = true := by decide +kernel

theorem count_17 : decide (Int.ofNat (sum natS (fun x => cntSq (znR (k 7)) (allZN 7) (g 7 x)) (allZN 7))
    = 17 - nthD LibEtaCurves40.C15a.cs 16) = true := by decide +kernel

theorem count_19 : decide (Int.ofNat (sum natS (fun x => cntSq (znR (k 8)) (allZN 8) (g 8 x)) (allZN 8))
    = 19 - nthD LibEtaCurves40.C15a.cs 18) = true := by decide +kernel

theorem count_23 : decide (Int.ofNat (sum natS (fun x => cntSq (znR (k 10)) (allZN 10) (g 10 x)) (allZN 10))
    = 23 - nthD LibEtaCurves40.C15a.cs 22) = true := by decide +kernel

theorem count_29 : decide (Int.ofNat (sum natS (fun x => cntSq (znR (k 13)) (allZN 13) (g 13 x)) (allZN 13))
    = 29 - nthD LibEtaCurves40.C15a.cs 28) = true := by decide +kernel

theorem count_31 : decide (Int.ofNat (sum natS (fun x => cntSq (znR (k 14)) (allZN 14) (g 14 x)) (allZN 14))
    = 31 - nthD LibEtaCurves40.C15a.cs 30) = true := by decide +kernel

theorem count_37 : decide (Int.ofNat (sum natS (fun x => cntSq (znR (k 17)) (allZN 17) (g 17 x)) (allZN 17))
    = 37 - nthD LibEtaCurves40.C15a.cs 36) = true := by decide +kernel

end LibEtaCurvesZp2.C15a

namespace LibEtaCurvesZp2.C27a
open DetChain LibRing LibSum LibSemi LibMod LibZp LibEulerCrit LibLegSum LibQuadCharFF LibConvList

/-- u² = g(x) = 4x³ + 0x² + 0x + -27: the 27a model [0, 0, 1, 0, -7] with u = 2y + a₁x + a₃ -/
def g (m : Nat) (x : ZN (k m)) : ZN (k m) :=
  (znR (k m)).add ((znR (k m)).add ((znR (k m)).add ((znR (k m)).mul (castZ (znR (k m)) (4)) (pw (znR (k m)) x 3)) ((znR (k m)).mul (castZ (znR (k m)) (0)) (pw (znR (k m)) x 2)))
    ((znR (k m)).mul (castZ (znR (k m)) (0)) x)) (castZ (znR (k m)) (-27))

set_option maxRecDepth 100000
theorem count_5 : decide (Int.ofNat (sum natS (fun x => cntSq (znR (k 1)) (allZN 1) (g 1 x)) (allZN 1))
    = 5 - nthD LibEtaCurves40.C27a.cs 4) = true := by decide +kernel

theorem count_7 : decide (Int.ofNat (sum natS (fun x => cntSq (znR (k 2)) (allZN 2) (g 2 x)) (allZN 2))
    = 7 - nthD LibEtaCurves40.C27a.cs 6) = true := by decide +kernel

theorem count_11 : decide (Int.ofNat (sum natS (fun x => cntSq (znR (k 4)) (allZN 4) (g 4 x)) (allZN 4))
    = 11 - nthD LibEtaCurves40.C27a.cs 10) = true := by decide +kernel

theorem count_13 : decide (Int.ofNat (sum natS (fun x => cntSq (znR (k 5)) (allZN 5) (g 5 x)) (allZN 5))
    = 13 - nthD LibEtaCurves40.C27a.cs 12) = true := by decide +kernel

theorem count_17 : decide (Int.ofNat (sum natS (fun x => cntSq (znR (k 7)) (allZN 7) (g 7 x)) (allZN 7))
    = 17 - nthD LibEtaCurves40.C27a.cs 16) = true := by decide +kernel

theorem count_19 : decide (Int.ofNat (sum natS (fun x => cntSq (znR (k 8)) (allZN 8) (g 8 x)) (allZN 8))
    = 19 - nthD LibEtaCurves40.C27a.cs 18) = true := by decide +kernel

theorem count_23 : decide (Int.ofNat (sum natS (fun x => cntSq (znR (k 10)) (allZN 10) (g 10 x)) (allZN 10))
    = 23 - nthD LibEtaCurves40.C27a.cs 22) = true := by decide +kernel

theorem count_29 : decide (Int.ofNat (sum natS (fun x => cntSq (znR (k 13)) (allZN 13) (g 13 x)) (allZN 13))
    = 29 - nthD LibEtaCurves40.C27a.cs 28) = true := by decide +kernel

theorem count_31 : decide (Int.ofNat (sum natS (fun x => cntSq (znR (k 14)) (allZN 14) (g 14 x)) (allZN 14))
    = 31 - nthD LibEtaCurves40.C27a.cs 30) = true := by decide +kernel

theorem count_37 : decide (Int.ofNat (sum natS (fun x => cntSq (znR (k 17)) (allZN 17) (g 17 x)) (allZN 17))
    = 37 - nthD LibEtaCurves40.C27a.cs 36) = true := by decide +kernel

end LibEtaCurvesZp2.C27a

#print axioms LibEtaCurvesZp2.C11a.count_3
#print axioms LibEtaCurvesZp2.C11a.count_5
#print axioms LibEtaCurvesZp2.C11a.count_7
#print axioms LibEtaCurvesZp2.C11a.count_13
#print axioms LibEtaCurvesZp2.C11a.count_17
#print axioms LibEtaCurvesZp2.C11a.count_19
#print axioms LibEtaCurvesZp2.C11a.count_23
#print axioms LibEtaCurvesZp2.C11a.count_29
#print axioms LibEtaCurvesZp2.C11a.count_31
#print axioms LibEtaCurvesZp2.C11a.count_37
#print axioms LibEtaCurvesZp2.C11a.count_41
#print axioms LibEtaCurvesZp2.C11a.count_43
#print axioms LibEtaCurvesZp2.C11a.count_47
#print axioms LibEtaCurvesZp2.C11a.count_53
#print axioms LibEtaCurvesZp2.C11a.count_59
#print axioms LibEtaCurvesZp2.C14a.count_3
#print axioms LibEtaCurvesZp2.C14a.count_5
#print axioms LibEtaCurvesZp2.C14a.count_11
#print axioms LibEtaCurvesZp2.C14a.count_13
#print axioms LibEtaCurvesZp2.C14a.count_17
#print axioms LibEtaCurvesZp2.C14a.count_19
#print axioms LibEtaCurvesZp2.C14a.count_23
#print axioms LibEtaCurvesZp2.C14a.count_29
#print axioms LibEtaCurvesZp2.C14a.count_31
#print axioms LibEtaCurvesZp2.C14a.count_37
#print axioms LibEtaCurvesZp2.C15a.count_7
#print axioms LibEtaCurvesZp2.C15a.count_11
#print axioms LibEtaCurvesZp2.C15a.count_13
#print axioms LibEtaCurvesZp2.C15a.count_17
#print axioms LibEtaCurvesZp2.C15a.count_19
#print axioms LibEtaCurvesZp2.C15a.count_23
#print axioms LibEtaCurvesZp2.C15a.count_29
#print axioms LibEtaCurvesZp2.C15a.count_31
#print axioms LibEtaCurvesZp2.C15a.count_37
#print axioms LibEtaCurvesZp2.C27a.count_5
#print axioms LibEtaCurvesZp2.C27a.count_7
#print axioms LibEtaCurvesZp2.C27a.count_11
#print axioms LibEtaCurvesZp2.C27a.count_13
#print axioms LibEtaCurvesZp2.C27a.count_17
#print axioms LibEtaCurvesZp2.C27a.count_19
#print axioms LibEtaCurvesZp2.C27a.count_23
#print axioms LibEtaCurvesZp2.C27a.count_29
#print axioms LibEtaCurvesZp2.C27a.count_31
#print axioms LibEtaCurvesZp2.C27a.count_37
