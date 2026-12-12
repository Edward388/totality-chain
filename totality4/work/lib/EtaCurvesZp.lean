/-
  lib/EtaCurvesZp.lean — T46 shared library (G2086c): for the curves y² = x³ + a₂x² + a₄x + a₆ of conductor 20, 24, 32
  (EtaCurves40), the eta coefficient a_p equals p − #{(x, y) ∈ 𝔽_p² : y² = f(x)} with the count in the form of
  LibPtsZp.point_count_Zp (allZN, cntSq), for odd primes p < 40, p ∤ N (kernel).  With point_count_Zp this gives
  a_p = −Σ_x χ(f(x)).  Lean 4 core only, no axioms.
-/
import lib.PtsZp
import lib.EtaCurves40
import lib.CastZ

namespace LibEtaCurvesZp
open DetChain LibRing LibSum LibSemi LibMod LibZp LibEulerCrit LibLegSum LibQuadCharFF

/-- **Count ⇒ character sum.** A `count_p` theorem below plus primality gives Σ_x χ(f x) = −a_p. -/
theorem chi_of_count (m : Nat) (hp : Prime1 (k m)) (f : ZN (k m) → ZN (k m)) (a : Int)
    (hc : decide (Int.ofNat (sum natS (fun x => cntSq (znR (k m)) (allZN m) (f x)) (allZN m)) = Int.ofNat (2 * m + 1 + 2) - a) = true) :
    sum (toSemi LibInt.intR) (fun x => chi (znR (k m)) (m + 1) (f x)) (allZN m) = -a := by
  have h := of_decide_eq_true hc
  rw [LibPtsZp.point_count_Zp m hp f] at h
  generalize sum (toSemi LibInt.intR) (fun x => chi (znR (k m)) (m + 1) (f x)) (allZN m) = S at h ⊢
  generalize Int.ofNat (2 * m + 1 + 2) = P at h
  have h' : P + S = P - a := h
  have e : S = (P + S) + -P := by lib_int
  rw [e, h']
  lib_int

end LibEtaCurvesZp

namespace LibEtaCurvesZp.C20a
open DetChain LibRing LibSum LibSemi LibMod LibZp LibEulerCrit LibLegSum LibQuadCharFF LibConvList LibCastZ

/-- the cubic x³ + a₂x² + a₄x + a₆ of 20a over ℤ/p, p = 2m + 3 -/
def f (m : Nat) (x : ZN (k m)) : ZN (k m) :=
  (znR (k m)).add ((znR (k m)).add ((znR (k m)).add (pw (znR (k m)) x 3) ((znR (k m)).mul (castZ (znR (k m)) (1)) (pw (znR (k m)) x 2)))
    ((znR (k m)).mul (castZ (znR (k m)) (4)) x)) (castZ (znR (k m)) (4))

set_option maxRecDepth 100000
theorem count_3 : decide (Int.ofNat (sum natS (fun x => cntSq (znR (k 0)) (allZN 0) (f 0 x)) (allZN 0))
    = 3 - nthD LibEtaCurves40.C20a.cs 2) = true := by decide +kernel

theorem count_7 : decide (Int.ofNat (sum natS (fun x => cntSq (znR (k 2)) (allZN 2) (f 2 x)) (allZN 2))
    = 7 - nthD LibEtaCurves40.C20a.cs 6) = true := by decide +kernel

theorem count_11 : decide (Int.ofNat (sum natS (fun x => cntSq (znR (k 4)) (allZN 4) (f 4 x)) (allZN 4))
    = 11 - nthD LibEtaCurves40.C20a.cs 10) = true := by decide +kernel

theorem count_13 : decide (Int.ofNat (sum natS (fun x => cntSq (znR (k 5)) (allZN 5) (f 5 x)) (allZN 5))
    = 13 - nthD LibEtaCurves40.C20a.cs 12) = true := by decide +kernel

theorem count_17 : decide (Int.ofNat (sum natS (fun x => cntSq (znR (k 7)) (allZN 7) (f 7 x)) (allZN 7))
    = 17 - nthD LibEtaCurves40.C20a.cs 16) = true := by decide +kernel

theorem count_19 : decide (Int.ofNat (sum natS (fun x => cntSq (znR (k 8)) (allZN 8) (f 8 x)) (allZN 8))
    = 19 - nthD LibEtaCurves40.C20a.cs 18) = true := by decide +kernel

theorem count_23 : decide (Int.ofNat (sum natS (fun x => cntSq (znR (k 10)) (allZN 10) (f 10 x)) (allZN 10))
    = 23 - nthD LibEtaCurves40.C20a.cs 22) = true := by decide +kernel

theorem count_29 : decide (Int.ofNat (sum natS (fun x => cntSq (znR (k 13)) (allZN 13) (f 13 x)) (allZN 13))
    = 29 - nthD LibEtaCurves40.C20a.cs 28) = true := by decide +kernel

theorem count_31 : decide (Int.ofNat (sum natS (fun x => cntSq (znR (k 14)) (allZN 14) (f 14 x)) (allZN 14))
    = 31 - nthD LibEtaCurves40.C20a.cs 30) = true := by decide +kernel

theorem count_37 : decide (Int.ofNat (sum natS (fun x => cntSq (znR (k 17)) (allZN 17) (f 17 x)) (allZN 17))
    = 37 - nthD LibEtaCurves40.C20a.cs 36) = true := by decide +kernel

end LibEtaCurvesZp.C20a


namespace LibEtaCurvesZp.C24a
open DetChain LibRing LibSum LibSemi LibMod LibZp LibEulerCrit LibLegSum LibQuadCharFF LibConvList LibCastZ

/-- the cubic x³ + a₂x² + a₄x + a₆ of 24a over ℤ/p, p = 2m + 3 -/
def f (m : Nat) (x : ZN (k m)) : ZN (k m) :=
  (znR (k m)).add ((znR (k m)).add ((znR (k m)).add (pw (znR (k m)) x 3) ((znR (k m)).mul (castZ (znR (k m)) (-1)) (pw (znR (k m)) x 2)))
    ((znR (k m)).mul (castZ (znR (k m)) (-4)) x)) (castZ (znR (k m)) (4))

set_option maxRecDepth 100000
theorem count_5 : decide (Int.ofNat (sum natS (fun x => cntSq (znR (k 1)) (allZN 1) (f 1 x)) (allZN 1))
    = 5 - nthD LibEtaCurves40.C24a.cs 4) = true := by decide +kernel

theorem count_7 : decide (Int.ofNat (sum natS (fun x => cntSq (znR (k 2)) (allZN 2) (f 2 x)) (allZN 2))
    = 7 - nthD LibEtaCurves40.C24a.cs 6) = true := by decide +kernel

theorem count_11 : decide (Int.ofNat (sum natS (fun x => cntSq (znR (k 4)) (allZN 4) (f 4 x)) (allZN 4))
    = 11 - nthD LibEtaCurves40.C24a.cs 10) = true := by decide +kernel

theorem count_13 : decide (Int.ofNat (sum natS (fun x => cntSq (znR (k 5)) (allZN 5) (f 5 x)) (allZN 5))
    = 13 - nthD LibEtaCurves40.C24a.cs 12) = true := by decide +kernel

theorem count_17 : decide (Int.ofNat (sum natS (fun x => cntSq (znR (k 7)) (allZN 7) (f 7 x)) (allZN 7))
    = 17 - nthD LibEtaCurves40.C24a.cs 16) = true := by decide +kernel

theorem count_19 : decide (Int.ofNat (sum natS (fun x => cntSq (znR (k 8)) (allZN 8) (f 8 x)) (allZN 8))
    = 19 - nthD LibEtaCurves40.C24a.cs 18) = true := by decide +kernel

theorem count_23 : decide (Int.ofNat (sum natS (fun x => cntSq (znR (k 10)) (allZN 10) (f 10 x)) (allZN 10))
    = 23 - nthD LibEtaCurves40.C24a.cs 22) = true := by decide +kernel

theorem count_29 : decide (Int.ofNat (sum natS (fun x => cntSq (znR (k 13)) (allZN 13) (f 13 x)) (allZN 13))
    = 29 - nthD LibEtaCurves40.C24a.cs 28) = true := by decide +kernel

theorem count_31 : decide (Int.ofNat (sum natS (fun x => cntSq (znR (k 14)) (allZN 14) (f 14 x)) (allZN 14))
    = 31 - nthD LibEtaCurves40.C24a.cs 30) = true := by decide +kernel

theorem count_37 : decide (Int.ofNat (sum natS (fun x => cntSq (znR (k 17)) (allZN 17) (f 17 x)) (allZN 17))
    = 37 - nthD LibEtaCurves40.C24a.cs 36) = true := by decide +kernel

end LibEtaCurvesZp.C24a


namespace LibEtaCurvesZp.C32a
open DetChain LibRing LibSum LibSemi LibMod LibZp LibEulerCrit LibLegSum LibQuadCharFF LibConvList LibCastZ

/-- the cubic x³ + a₂x² + a₄x + a₆ of 32a over ℤ/p, p = 2m + 3 -/
def f (m : Nat) (x : ZN (k m)) : ZN (k m) :=
  (znR (k m)).add ((znR (k m)).add ((znR (k m)).add (pw (znR (k m)) x 3) ((znR (k m)).mul (castZ (znR (k m)) (0)) (pw (znR (k m)) x 2)))
    ((znR (k m)).mul (castZ (znR (k m)) (4)) x)) (castZ (znR (k m)) (0))

set_option maxRecDepth 100000
theorem count_3 : decide (Int.ofNat (sum natS (fun x => cntSq (znR (k 0)) (allZN 0) (f 0 x)) (allZN 0))
    = 3 - nthD LibEtaCurves40.C32a.cs 2) = true := by decide +kernel

theorem count_5 : decide (Int.ofNat (sum natS (fun x => cntSq (znR (k 1)) (allZN 1) (f 1 x)) (allZN 1))
    = 5 - nthD LibEtaCurves40.C32a.cs 4) = true := by decide +kernel

theorem count_7 : decide (Int.ofNat (sum natS (fun x => cntSq (znR (k 2)) (allZN 2) (f 2 x)) (allZN 2))
    = 7 - nthD LibEtaCurves40.C32a.cs 6) = true := by decide +kernel

theorem count_11 : decide (Int.ofNat (sum natS (fun x => cntSq (znR (k 4)) (allZN 4) (f 4 x)) (allZN 4))
    = 11 - nthD LibEtaCurves40.C32a.cs 10) = true := by decide +kernel

theorem count_13 : decide (Int.ofNat (sum natS (fun x => cntSq (znR (k 5)) (allZN 5) (f 5 x)) (allZN 5))
    = 13 - nthD LibEtaCurves40.C32a.cs 12) = true := by decide +kernel

theorem count_17 : decide (Int.ofNat (sum natS (fun x => cntSq (znR (k 7)) (allZN 7) (f 7 x)) (allZN 7))
    = 17 - nthD LibEtaCurves40.C32a.cs 16) = true := by decide +kernel

theorem count_19 : decide (Int.ofNat (sum natS (fun x => cntSq (znR (k 8)) (allZN 8) (f 8 x)) (allZN 8))
    = 19 - nthD LibEtaCurves40.C32a.cs 18) = true := by decide +kernel

theorem count_23 : decide (Int.ofNat (sum natS (fun x => cntSq (znR (k 10)) (allZN 10) (f 10 x)) (allZN 10))
    = 23 - nthD LibEtaCurves40.C32a.cs 22) = true := by decide +kernel

theorem count_29 : decide (Int.ofNat (sum natS (fun x => cntSq (znR (k 13)) (allZN 13) (f 13 x)) (allZN 13))
    = 29 - nthD LibEtaCurves40.C32a.cs 28) = true := by decide +kernel

theorem count_31 : decide (Int.ofNat (sum natS (fun x => cntSq (znR (k 14)) (allZN 14) (f 14 x)) (allZN 14))
    = 31 - nthD LibEtaCurves40.C32a.cs 30) = true := by decide +kernel

theorem count_37 : decide (Int.ofNat (sum natS (fun x => cntSq (znR (k 17)) (allZN 17) (f 17 x)) (allZN 17))
    = 37 - nthD LibEtaCurves40.C32a.cs 36) = true := by decide +kernel

end LibEtaCurvesZp.C32a

#print axioms LibEtaCurvesZp.chi_of_count
#print axioms LibEtaCurvesZp.C20a.count_3
#print axioms LibEtaCurvesZp.C20a.count_7
#print axioms LibEtaCurvesZp.C20a.count_11
#print axioms LibEtaCurvesZp.C20a.count_13
#print axioms LibEtaCurvesZp.C20a.count_17
#print axioms LibEtaCurvesZp.C20a.count_19
#print axioms LibEtaCurvesZp.C20a.count_23
#print axioms LibEtaCurvesZp.C20a.count_29
#print axioms LibEtaCurvesZp.C20a.count_31
#print axioms LibEtaCurvesZp.C20a.count_37
#print axioms LibEtaCurvesZp.C24a.count_5
#print axioms LibEtaCurvesZp.C24a.count_7
#print axioms LibEtaCurvesZp.C24a.count_11
#print axioms LibEtaCurvesZp.C24a.count_13
#print axioms LibEtaCurvesZp.C24a.count_17
#print axioms LibEtaCurvesZp.C24a.count_19
#print axioms LibEtaCurvesZp.C24a.count_23
#print axioms LibEtaCurvesZp.C24a.count_29
#print axioms LibEtaCurvesZp.C24a.count_31
#print axioms LibEtaCurvesZp.C24a.count_37
#print axioms LibEtaCurvesZp.C32a.count_3
#print axioms LibEtaCurvesZp.C32a.count_5
#print axioms LibEtaCurvesZp.C32a.count_7
#print axioms LibEtaCurvesZp.C32a.count_11
#print axioms LibEtaCurvesZp.C32a.count_13
#print axioms LibEtaCurvesZp.C32a.count_17
#print axioms LibEtaCurvesZp.C32a.count_19
#print axioms LibEtaCurvesZp.C32a.count_23
#print axioms LibEtaCurvesZp.C32a.count_29
#print axioms LibEtaCurvesZp.C32a.count_31
#print axioms LibEtaCurvesZp.C32a.count_37
