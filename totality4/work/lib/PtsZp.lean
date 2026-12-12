/-
  lib/PtsZp.lean — T46 shared library (G2086a): the exact point count of LibQuadCharFF specialised to 𝔽_p (p = 2m + 3 prime),
  where both sides are also computable by the kernel.

    point_count_Zp   #{(x, y) ∈ 𝔽_p² : y² = f(x)} = p + Σ_x χ(f(x))      (Int, χ = LibQuadCharFF.chi with h = m + 1)
    cnt32a_7         y² = x³ + 4x over 𝔽_7: 7 affine points, by `decide +kernel`
    chi32a_7         and Σ_x χ(x³ + 4x) = 0 (consistent with point_count_Zp)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.FFInst
import lib.QuadCharFF
import lib.CubicCrit
import lib.Jacobsthal

namespace LibPtsZp
open DetChain LibRing LibSum LibSemi LibMod LibZp LibEulerCrit LibLegSum LibQuadCharFF

variable (m : Nat) (hp : Prime1 (k m))

include hp in
/-- **Exact point count over 𝔽_p.** -/
theorem point_count_Zp (f : ZN (k m) → ZN (k m)) :
    Int.ofNat (sum natS (fun x => cntSq (znR (k m)) (allZN m) (f x)) (allZN m))
      = Int.add (Int.ofNat (2 * m + 1 + 2)) (sum (toSemi LibInt.intR) (fun x => chi (znR (k m)) (m + 1) (f x)) (allZN m)) :=
  point_count_Z (znR (k m)) (LibZp.zp_noZD (k m) hp) (LibCubicCrit.one_ne_zero' m) (allZN m) (LibFFInst.dist_allZN m)
    (LibFFInst.mem_allZN m) (2 * m + 1)
    (by rw [LibJac.len_allZN m]; show 2 * (m + 1) + 1 = 2 * m + 1 + 2; lib_nat)
    (fun x hx => LibFermat.fermat_unit (k m) hp x hx) (LibFFInst.castN_p_zero m) (m + 1)
    (by show 2 * m + 1 + 1 = 2 * (m + 1); lib_nat) f

def f32a (x : ZN (k 2)) : ZN (k 2) := (znR (k 2)).add (pw (znR (k 2)) x 3) ((znR (k 2)).mul (castN (znR (k 2)) 4) x)

theorem cnt32a_7 : sum natS (fun x => cntSq (znR (k 2)) (allZN 2) (f32a x)) (allZN 2) = 7 := by decide +kernel

theorem chi32a_7 : sum (toSemi LibInt.intR) (fun x => chi (znR (k 2)) 3 (f32a x)) (allZN 2) = 0 := by decide +kernel

end LibPtsZp

#print axioms LibPtsZp.point_count_Zp
#print axioms LibPtsZp.cnt32a_7
#print axioms LibPtsZp.chi32a_7
