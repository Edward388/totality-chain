/-
  lang/CPow — T51 / G4 (b1) at all n, (pp2) step (w3): **the conic count at an odd prime power**: for p = 2m + 3
  prime, p ∤ 11, and E k + 1 = p^(k+1),
    C(E k) = p^k (p − χ_p(−11)) = PPConv.Cc p χ (k + 1)
  (k = 0: lang/CBridge.c_prime; k → k + 1: lang/CLift.c_lift).
  Lean 4 core only, proofs by hand (lib_int, lib_nat), no axioms.
-/
import lang.CLift
import lang.CBridge
import lang.PPConv
import lib.IntRing
import lib.RingTac

namespace CPow

open FTAChain DetChain YMChain FiniteRecChain ZMod CMInert QChar

/-- E m k + 1 = (2m + 3)^(k+1). -/
def E (m : Nat) : Nat → Nat
  | 0 => 2 * m + 1 + 1
  | k + 1 => (2 * m + 1 + 1 + 1) * E m k + (2 * m + 1 + 1)

theorem E_succ (m k : Nat) : E m (k + 1) + 1 = (2 * m + 1 + 1 + 1) * (E m k + 1) := by
  show (2 * m + 1 + 1 + 1) * E m k + (2 * m + 1 + 1) + 1 = (2 * m + 1 + 1 + 1) * (E m k + 1)
  generalize E m k = e
  lib_nat

theorem E_dv (m : Nat) : ∀ k, Dv (2 * m + 1 + 1 + 1) (E m k + 1)
  | 0 => dv_refl _
  | k + 1 => ⟨E m k + 1, (E_succ m k).trans (nmul_comm _ _)⟩

theorem c_pow (m : Nat) (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1)
    (h11d : ¬ Dv (2 * m + 1 + 1 + 1) 11) (h11 : CountP.eleven m ≠ (ring (2 * m + 1 + 1)).zero) : ∀ k,
    CMult.C (E m k) = PPConv.Cc ((2 * m + 1 + 1 + 1 : Nat) : Int)
      (chi m ((ring (2 * m + 1 + 1)).neg (CountP.eleven m))) (k + 1)
  | 0 => by
    show CMult.C (2 * m + 1 + 1) = 1 * (((2 * m + 1 + 1 + 1 : Nat) : Int) - chi m ((ring (2 * m + 1 + 1)).neg (CountP.eleven m)))
    rw [CBridge.c_prime m hpr h11]
    generalize chi m ((ring (2 * m + 1 + 1)).neg (CountP.eleven m)) = x
    generalize ((2 * m + 1 + 1 + 1 : Nat) : Int) = p
    lib_int
  | k + 1 => by
    rw [CLift.c_lift (2 * m + 1) (E m k) (E m (k + 1)) hpr h11d (E_dv m k) (E_succ m k), c_pow m hpr h11d h11 k]
    show ((2 * m + 1 + 1 + 1 : Nat) : Int) * (PPConv.pw ((2 * m + 1 + 1 + 1 : Nat) : Int) k * (((2 * m + 1 + 1 + 1 : Nat) : Int) - (chi m ((ring (2 * m + 1 + 1)).neg (CountP.eleven m)))))
      = ((2 * m + 1 + 1 + 1 : Nat) : Int) * PPConv.pw ((2 * m + 1 + 1 + 1 : Nat) : Int) k * (((2 * m + 1 + 1 + 1 : Nat) : Int) - (chi m ((ring (2 * m + 1 + 1)).neg (CountP.eleven m))))
    generalize (chi m ((ring (2 * m + 1 + 1)).neg (CountP.eleven m))) = x
    generalize PPConv.pw ((2 * m + 1 + 1 + 1 : Nat) : Int) k = w
    generalize ((2 * m + 1 + 1 + 1 : Nat) : Int) = p
    lib_int

end CPow

#print axioms CPow.E
#print axioms CPow.E_succ
#print axioms CPow.E_dv
#print axioms CPow.c_pow
