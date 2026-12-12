/-
  lib/NilCoef.lean — T46 shared library, cycle 718 (G604): traces and coefficients of strictly upper-triangular matrices.

    nil_trace   N strictly upper triangular ⇒ tr N^{k+1} = 0
    nil_coef    N strictly upper triangular ⇒ c_{k+1}(N) = 0   (hence det(I − xN) = 1)
  Lean 4 core only, no axioms.
-/
import lib.TriCH

namespace LibNilCoef
open DetChain LibRing LibSum

variable {R : Type} (K : CRing R)

theorem nil_trace (n k : Nat) (N : Nat → Nat → R) (hN : ∀ s t, t ≤ s → N s t = K.zero) :
    LibMat.trace (toSemi K) n (LibMat.mpow (toSemi K) n N (k + 1)) = K.zero := by
  rw [LibTriEuler.tri_psum K N (k + 1) n (fun a b hab _ => hN a b (Nat.le_of_lt hab))]
  apply LibTriCH.sum_zero_of; intro i
  rw [hN i i (Nat.le_refl i)]
  show K.mul (pw K K.zero k) K.zero = K.zero; generalize pw K K.zero k = p; lib_ring

theorem nil_coef (n k : Nat) (N : Nat → Nat → R) (hN : ∀ s t, t ≤ s → N s t = K.zero) :
    LibCharPolyC.c K (k + 1) n N = K.zero := by
  rw [LibTriCoefAll.c_upper K (k + 1) n N (fun s t h => hN s t (Nat.le_of_lt h)),
    LibEsymMore.esym_congr K n (k + 1) _ (fun _ => K.mul K.zero K.one) (fun i => by rw [hN i i (Nat.le_refl i)]; lib_ring),
    LibEsymMore.esym_scale]
  show K.mul (K.mul (pw K K.zero k) K.zero) _ = K.zero
  generalize pw K K.zero k = p; generalize LibTriCoefAll.esym K n (k + 1) (fun _ => K.one) = e; lib_ring

end LibNilCoef

#print axioms LibNilCoef.nil_trace
#print axioms LibNilCoef.nil_coef
