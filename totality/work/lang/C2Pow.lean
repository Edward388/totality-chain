/-
  lang/C2Pow — T51 / G4 (b1) at all n, (pp2) step (w3) at p = 2: **the conic count at a power of 2**:
  for F k + 1 = 2^(k+1),
    C(F k) = 2^k · 3 = PPConv.Cc 2 (−1) (k + 1)          (2 is inert in ℤ[θ], χ(2) = −1)
  (k = 0: lang/C2Val.c_two; k → k + 1: lang/CLift.c_lift at p = 2).
  Lean 4 core only, proofs by hand (lib_int, lib_nat), no axioms.
-/
import lang.CLift
import lang.C2Val
import lang.PPConv
import lang.StrongMult1
import lib.IntRing
import lib.RingTac

namespace C2Pow

open FTAChain ZMod

/-- F k + 1 = 2^(k+1). -/
def F : Nat → Nat
  | 0 => 1
  | k + 1 => 2 * F k + 1

theorem F_succ (k : Nat) : F (k + 1) + 1 = (0 + 1 + 1) * (F k + 1) := by
  show 2 * F k + 1 + 1 = (0 + 1 + 1) * (F k + 1)
  generalize F k = e
  lib_nat

theorem F_dv : ∀ k, Dv (0 + 1 + 1) (F k + 1)
  | 0 => dv_refl _
  | k + 1 => ⟨F k + 1, (F_succ k).trans (nmul_comm _ _)⟩

theorem two_ndv11 : ¬ Dv (0 + 1 + 1) 11 := fun h => Nat.noConfusion (dv_md_zero 1 11 h)

theorem c_two_pow : ∀ k, CMult.C (F k) = PPConv.Cc 2 (-1) (k + 1)
  | 0 => C2Val.c_two
  | k + 1 => by
    rw [CLift.c_lift 0 (F k) (F (k + 1)) StrongMult1.two_prime two_ndv11 (F_dv k) (F_succ k), c_two_pow k]
    show (2 : Int) * (PPConv.pw 2 k * (2 - (-1))) = 2 * PPConv.pw 2 k * (2 - (-1))
    generalize PPConv.pw 2 k = w
    lib_int

end C2Pow

#print axioms C2Pow.F
#print axioms C2Pow.F_succ
#print axioms C2Pow.F_dv
#print axioms C2Pow.two_ndv11
#print axioms C2Pow.c_two_pow
