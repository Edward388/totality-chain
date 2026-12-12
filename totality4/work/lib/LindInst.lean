/-
  lib/LindInst.lean — T46 shared library (G2153): instances of LindGen.lindP — for each prime
  P ∈ {17, 41, 97, 137, 193, 241, 313} (all P ≡ 1 mod 8 below 400 with 2 not a fourth power mod P),
  2w² = u⁴ − P v⁴ has no integer point with gcd(u, v) = 1.  Each instance: primality (decide), the residue table
  tabQ4 (P² rows, decide), and witnesses √2, √−1 mod P (checked with core %, bridged by LibNatMod.mod_eq_md).
  Lean 4 core only, no axioms.
-/
import lib.LindGen

namespace LibLindInst
open LibMod LibNatMod LibLindGen


/-- 2w² = u⁴ − 17v⁴ has no primitive integer point (√2 ≡ 6, √−1 ≡ 4 mod 17) -/
theorem lind17 {u v w s r : Int} (huv : s * u + r * v = 1)
    (e : 2 * (w * w) = u * u * (u * u) - 17 * (v * v * (v * v))) : False :=
  lindP (a := 4) (LibFTAB.pr_of_isPrimeB (by decide +kernel)) (by decide +kernel)
    ⟨6, (mod_eq_md (PP_pos 4) (6 * 6)).symm.trans
      ((show 6 * 6 % PP 4 = 2 % PP 4 by decide +kernel).trans (mod_eq_md (PP_pos 4) 2))⟩ (i := 4)
    ((mod_eq_md (PP_pos 4) (4 * 4)).symm.trans
      ((show 4 * 4 % PP 4 = (4 + 4 + (4 + 4)) % PP 4 by decide +kernel).trans (mod_eq_md (PP_pos 4) _))) huv e

/-- 2w² = u⁴ − 41v⁴ has no primitive integer point (√2 ≡ 17, √−1 ≡ 9 mod 41) -/
theorem lind41 {u v w s r : Int} (huv : s * u + r * v = 1)
    (e : 2 * (w * w) = u * u * (u * u) - 41 * (v * v * (v * v))) : False :=
  lindP (a := 10) (LibFTAB.pr_of_isPrimeB (by decide +kernel)) (by decide +kernel)
    ⟨17, (mod_eq_md (PP_pos 10) (17 * 17)).symm.trans
      ((show 17 * 17 % PP 10 = 2 % PP 10 by decide +kernel).trans (mod_eq_md (PP_pos 10) 2))⟩ (i := 9)
    ((mod_eq_md (PP_pos 10) (9 * 9)).symm.trans
      ((show 9 * 9 % PP 10 = (10 + 10 + (10 + 10)) % PP 10 by decide +kernel).trans (mod_eq_md (PP_pos 10) _))) huv e

/-- 2w² = u⁴ − 97v⁴ has no primitive integer point (√2 ≡ 14, √−1 ≡ 22 mod 97) -/
theorem lind97 {u v w s r : Int} (huv : s * u + r * v = 1)
    (e : 2 * (w * w) = u * u * (u * u) - 97 * (v * v * (v * v))) : False :=
  lindP (a := 24) (LibFTAB.pr_of_isPrimeB (by decide +kernel)) (by decide +kernel)
    ⟨14, (mod_eq_md (PP_pos 24) (14 * 14)).symm.trans
      ((show 14 * 14 % PP 24 = 2 % PP 24 by decide +kernel).trans (mod_eq_md (PP_pos 24) 2))⟩ (i := 22)
    ((mod_eq_md (PP_pos 24) (22 * 22)).symm.trans
      ((show 22 * 22 % PP 24 = (24 + 24 + (24 + 24)) % PP 24 by decide +kernel).trans (mod_eq_md (PP_pos 24) _))) huv e

/-- 2w² = u⁴ − 137v⁴ has no primitive integer point (√2 ≡ 31, √−1 ≡ 37 mod 137) -/
theorem lind137 {u v w s r : Int} (huv : s * u + r * v = 1)
    (e : 2 * (w * w) = u * u * (u * u) - 137 * (v * v * (v * v))) : False :=
  lindP (a := 34) (LibFTAB.pr_of_isPrimeB (by decide +kernel)) (by decide +kernel)
    ⟨31, (mod_eq_md (PP_pos 34) (31 * 31)).symm.trans
      ((show 31 * 31 % PP 34 = 2 % PP 34 by decide +kernel).trans (mod_eq_md (PP_pos 34) 2))⟩ (i := 37)
    ((mod_eq_md (PP_pos 34) (37 * 37)).symm.trans
      ((show 37 * 37 % PP 34 = (34 + 34 + (34 + 34)) % PP 34 by decide +kernel).trans (mod_eq_md (PP_pos 34) _))) huv e

/-- 2w² = u⁴ − 193v⁴ has no primitive integer point (√2 ≡ 52, √−1 ≡ 81 mod 193) -/
theorem lind193 {u v w s r : Int} (huv : s * u + r * v = 1)
    (e : 2 * (w * w) = u * u * (u * u) - 193 * (v * v * (v * v))) : False :=
  lindP (a := 48) (LibFTAB.pr_of_isPrimeB (by decide +kernel)) (by decide +kernel)
    ⟨52, (mod_eq_md (PP_pos 48) (52 * 52)).symm.trans
      ((show 52 * 52 % PP 48 = 2 % PP 48 by decide +kernel).trans (mod_eq_md (PP_pos 48) 2))⟩ (i := 81)
    ((mod_eq_md (PP_pos 48) (81 * 81)).symm.trans
      ((show 81 * 81 % PP 48 = (48 + 48 + (48 + 48)) % PP 48 by decide +kernel).trans (mod_eq_md (PP_pos 48) _))) huv e

/-- 2w² = u⁴ − 241v⁴ has no primitive integer point (√2 ≡ 22, √−1 ≡ 64 mod 241) -/
theorem lind241 {u v w s r : Int} (huv : s * u + r * v = 1)
    (e : 2 * (w * w) = u * u * (u * u) - 241 * (v * v * (v * v))) : False :=
  lindP (a := 60) (LibFTAB.pr_of_isPrimeB (by decide +kernel)) (by decide +kernel)
    ⟨22, (mod_eq_md (PP_pos 60) (22 * 22)).symm.trans
      ((show 22 * 22 % PP 60 = 2 % PP 60 by decide +kernel).trans (mod_eq_md (PP_pos 60) 2))⟩ (i := 64)
    ((mod_eq_md (PP_pos 60) (64 * 64)).symm.trans
      ((show 64 * 64 % PP 60 = (60 + 60 + (60 + 60)) % PP 60 by decide +kernel).trans (mod_eq_md (PP_pos 60) _))) huv e

/-- 2w² = u⁴ − 313v⁴ has no primitive integer point (√2 ≡ 120, √−1 ≡ 25 mod 313) -/
theorem lind313 {u v w s r : Int} (huv : s * u + r * v = 1)
    (e : 2 * (w * w) = u * u * (u * u) - 313 * (v * v * (v * v))) : False :=
  lindP (a := 78) (LibFTAB.pr_of_isPrimeB (by decide +kernel)) (by decide +kernel)
    ⟨120, (mod_eq_md (PP_pos 78) (120 * 120)).symm.trans
      ((show 120 * 120 % PP 78 = 2 % PP 78 by decide +kernel).trans (mod_eq_md (PP_pos 78) 2))⟩ (i := 25)
    ((mod_eq_md (PP_pos 78) (25 * 25)).symm.trans
      ((show 25 * 25 % PP 78 = (78 + 78 + (78 + 78)) % PP 78 by decide +kernel).trans (mod_eq_md (PP_pos 78) _))) huv e

end LibLindInst

#print axioms LibLindInst.lind17
#print axioms LibLindInst.lind41
#print axioms LibLindInst.lind97
#print axioms LibLindInst.lind137
#print axioms LibLindInst.lind193
#print axioms LibLindInst.lind241
#print axioms LibLindInst.lind313
