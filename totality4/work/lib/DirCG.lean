/-
  lib/DirCG.lean — T46 shared library, cycle 803 (G748): global Clebsch–Gordan L(π ⊗ Sym²π) = L(Sym³π)·L(ω ⊗ π).

  A 2×2 A_p for each prime; if the prime-power values of the multiplicative f (A⊗Sym²A), g (Sym³A), h (dA) are the coefficients of the inverse local factors, then
    cg_euler    f = g ⋆ h   (all n > 0)
  Lean 4 core only, no axioms.
-/
import lib.CGCoefTP

namespace LibDirCG
open DetChain LibRing LibTPoly LibTPInv LibTPDirichlet LibPrimePow LibSym2 LibSym3 LibKron LibKronDetGen

variable {R : Type} (K : CRing R)

/-- **Global Clebsch–Gordan.** -/
theorem cg_euler (Ap : Nat → Nat → Nat → R) (f g h : Nat → R)
    (hf : LibDirConv.Mult K f) (hg : LibDirConv.Mult K g) (hh : LibDirConv.Mult K h)
    (hfl : ∀ p k, Prime p → f (p ^ k) = coeff K k (tinv K k (Dm K k 6 (fl 3 (kron K (Ap p) (s2 K (Ap p)))))) k)
    (hgl : ∀ p j N, Prime p → j ≤ N → g (p ^ j) = coeff K N (tinv K N (Dm K N 4 (s3 K (Ap p)))) j)
    (hhl : ∀ p j N, Prime p → j ≤ N → h (p ^ j) = coeff K N (tinv K N (Dm K N 2 (LibCGCoefTP.dA K (Ap p)))) j) :
    ∀ x, 0 < x → f x = LibDirConv.dconv K g h x := fun x hx =>
  LibMultUnique.mult_unique K f _ hf (LibDirConv.dconv_mult K g h hg hh)
    (fun p k hp => by
      rw [hfl p k hp, LibDirLocal.dconv_local_mul K hp k 4 2 k (Nat.le_refl k) (s3 K (Ap p)) (LibCGCoefTP.dA K (Ap p)) g h
        (fun j hj => hgl p j k hp hj) (fun j hj => hhl p j k hp hj)]
      exact congrArg (fun T => coeff K k (tinv K k T) k) (LibCGCoefTP.Dm_cg K (Ap p) k))
    x x (Nat.le_refl x) hx

end LibDirCG

#print axioms LibDirCG.cg_euler
