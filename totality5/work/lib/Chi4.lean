/-
  lib/Chi4.lean — T46 shared library (G1512, ladder to Jacobi's two-square formula): the character χ₋₄.

    F4 u           value on residues: F4 1 = 1, F4 3 = −1, F4 0 = F4 2 = 0
    chi4 d         F4 (d mod 4)
    F4_mul         F4 (uv mod 4) = F4 u · F4 v   (u, v < 4)
    chi4_cmult     χ₋₄ is completely multiplicative, χ₋₄(1) = 1
    e4_eig         E = χ₋₄ ⋆ 1 (E(n) = Σ_{d∣n} χ₋₄(d)) is a T_p-eigenvector with factor χ₋₄(p), eigenvalue 1 + χ₋₄(p)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EisBridge

namespace LibChi4
open DetChain LibRing LibMod LibHeckeOp LibPrimePow

variable {R : Type} (K : CRing R)

def F4 : Nat → R
  | 1 => K.one
  | 3 => K.neg K.one
  | _ => K.zero

def chi4 (d : Nat) : R := F4 K (md 4 d)

theorem F4_mul : ∀ u v, u < 4 → v < 4 → F4 K (md 4 (u * v)) = K.mul (F4 K u) (F4 K v)
  | 0, 0, _, _ => by show K.zero = K.mul K.zero K.zero; lib_ring
  | 0, 1, _, _ => by show K.zero = K.mul K.zero K.one; lib_ring
  | 0, 2, _, _ => by show K.zero = K.mul K.zero K.zero; lib_ring
  | 0, 3, _, _ => by show K.zero = K.mul K.zero (K.neg K.one); lib_ring
  | 1, 0, _, _ => by show K.zero = K.mul K.one K.zero; lib_ring
  | 1, 1, _, _ => by show K.one = K.mul K.one K.one; lib_ring
  | 1, 2, _, _ => by show K.zero = K.mul K.one K.zero; lib_ring
  | 1, 3, _, _ => by show K.neg K.one = K.mul K.one (K.neg K.one); lib_ring
  | 2, 0, _, _ => by show K.zero = K.mul K.zero K.zero; lib_ring
  | 2, 1, _, _ => by show K.zero = K.mul K.zero K.one; lib_ring
  | 2, 2, _, _ => by show K.zero = K.mul K.zero K.zero; lib_ring
  | 2, 3, _, _ => by show K.zero = K.mul K.zero (K.neg K.one); lib_ring
  | 3, 0, _, _ => by show K.zero = K.mul (K.neg K.one) K.zero; lib_ring
  | 3, 1, _, _ => by show K.neg K.one = K.mul (K.neg K.one) K.one; lib_ring
  | 3, 2, _, _ => by show K.zero = K.mul (K.neg K.one) K.zero; lib_ring
  | 3, 3, _, _ => by show K.one = K.mul (K.neg K.one) (K.neg K.one); lib_ring
  | u + 4, _, h, _ => absurd h (fun h' => Nat.lt_irrefl 4 (Nat.lt_of_le_of_lt (Nat.le_add_left 4 u) h'))
  | _, v + 4, _, h => absurd h (fun h' => Nat.lt_irrefl 4 (Nat.lt_of_le_of_lt (Nat.le_add_left 4 v) h'))

theorem chi4_mul (x y : Nat) : chi4 K (x * y) = K.mul (chi4 K x) (chi4 K y) := by
  unfold chi4
  rw [md_mul (n := 4) (by decide) x y]
  exact F4_mul K _ _ (md_lt (n := 4) (by decide) x) (md_lt (n := 4) (by decide) y)

theorem chi4_one : chi4 K 1 = K.one := rfl

theorem chi4_cmult : LibDirTwist.CMult K (chi4 K) := ⟨chi4_one K, chi4_mul K⟩

theorem e4_eig : ∀ p, Prime p → ∀ n,
    hk K p (K.mul (chi4 K p) (LibDivFun.one1 K p)) (LibEisGen.e K (chi4 K) (LibDivFun.one1 K)) n
      = K.mul (K.add (chi4 K p) (LibDivFun.one1 K p)) (LibEisGen.e K (chi4 K) (LibDivFun.one1 K) n) := fun p hp n => by
  rw [← LibEisGen.e_prime K (chi4 K) (LibDivFun.one1 K) (chi4_cmult K) (LibEisBridge.one1_cmult K) hp]
  exact LibEisGen.e_eig K _ _ (chi4_cmult K) (LibEisBridge.one1_cmult K) p hp n

end LibChi4

#print axioms LibChi4.F4_mul
#print axioms LibChi4.chi4_mul
#print axioms LibChi4.chi4_one
#print axioms LibChi4.chi4_cmult
#print axioms LibChi4.e4_eig
