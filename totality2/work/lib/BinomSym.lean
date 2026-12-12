/-
  lib/BinomSym.lean — T46 shared library, cycle 232: symmetry and sum of squares of binomial coefficients.

    C_eq_frob      LibBinom.C = FrobChain.C (the binomial coefficients common to the three trees, same Pascal recursion)
    C_symm         i ≤ n ⇒ C(n, i) = C(n, n − i)          (moved from DefectChain.C_symm)
    C_symm_add     a + b = n ⇒ C(n, a) = C(n, b)
    sum_sq         Σ_{i ≤ n} C(n, i)² = C(2n, n)         (LibVandermonde.central_sq + symmetry)
  Lean 4 core only, no axioms.
-/
import lib.Vandermonde
import DefectChain

namespace LibBinomSym
open LibBinom LibSum LibSemi LibVandermonde

theorem C_eq_frob : ∀ n k, C n k = FrobChain.C n k
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | _ + 1, 0 => rfl
  | n + 1, k + 1 => by
    show C n k + C n (k + 1) = FrobChain.C n k + FrobChain.C n (k + 1)
    rw [C_eq_frob n k, C_eq_frob n (k + 1)]

theorem C_symm_add (n a b : Nat) (h : a + b = n) : C n a = C n b := by
  rw [C_eq_frob, C_eq_frob]; exact DefectChain.C_symm_add n a b h

theorem C_symm (n i : Nat) (h : i ≤ n) : C n i = C n (n - i) := by
  rw [C_eq_frob, C_eq_frob]; exact DefectChain.C_symm n i h

/-- **Σ_{i ≤ n} C(n, i)² = C(2n, n).** -/
theorem sum_sq (n : Nat) : sum natS (fun i => C n i * C n i) (rng (n + 1)) = C (2 * n) n := by
  rw [← central_sq n, conv_sum]
  apply sum_ext_mem natS; intro i hi
  rw [← C_symm n i (Nat.le_of_lt_succ (mem_rng hi))]

end LibBinomSym

#print axioms LibBinomSym.C_eq_frob
#print axioms LibBinomSym.C_symm_add
#print axioms LibBinomSym.C_symm
#print axioms LibBinomSym.sum_sq
