/-
  lang/ValArith — T49 (O3') (v1): **valuation arithmetic** in any commutative ring with a nilpotent P.
    val_mul    (P^a U)(P^b U') = P^(a+b) (U U')
    val_pow    (P^a U)^n = P^(a n) U^n
    val_zero   P^N = 0, N ≤ a ⇒ P^a U = 0
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.SymProdZ

namespace ValArith

open Frobenius

variable {R : Type} (K : DetChain.CRing R)

theorem val_mul (P U U' : R) (a b : Nat) :
    K.mul (K.mul (pw K P a) U) (K.mul (pw K P b) U') = K.mul (pw K P (a + b)) (K.mul U U') := by
  rw [SymProdW.pw_add]
  generalize pw K P a = A
  generalize pw K P b = B
  lib_ring

theorem val_pow (P U : R) (a : Nat) : ∀ n, pw K (K.mul (pw K P a) U) n = K.mul (pw K P (a * n)) (pw K U n)
  | 0 => by show K.one = K.mul K.one K.one; lib_ring
  | n + 1 => by
    show K.mul (pw K (K.mul (pw K P a) U) n) (K.mul (pw K P a) U) = K.mul (pw K P (a * n + a)) (K.mul (pw K U n) U)
    rw [val_pow P U a n, val_mul]

theorem val_zero (P U : R) (N a : Nat) (hN : pw K P N = K.zero) (ha : N ≤ a) : K.mul (pw K P a) U = K.zero := by
  obtain ⟨d, hd⟩ := SymProdZ.le_ex ha
  rw [← hd, SymProdW.pw_add, hN]
  lib_ring

end ValArith

#print axioms ValArith.val_mul
#print axioms ValArith.val_pow
#print axioms ValArith.val_zero
