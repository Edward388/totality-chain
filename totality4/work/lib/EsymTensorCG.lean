/-
  lib/EsymTensorCG.lean — T46 shared library: the trace of the tensor-product root list (lib/EsymProdL) decomposed
  by the Clebsch-Gordan sum of lib/TlatSymCG, so the list picture and the recursion picture meet in one statement.
    pw_one_eq  c^1 = c
    st_step1   st(a, d, m, 1) = t_{m+1}(a, d)
    tensor_cg  e_1(prodList (rts (n+r)) (rts n)) = Σ_{j ≤ n} d^j t_{r+2(n-j)+1}(a, d)
    tensor_std n = 1: e_1 = t_{r+3} + d t_{r+1}        (Sym^m tensor std = Sym^{m+1} + Sym^{m-1} tensor det)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymProdRS

namespace LibEsymTensorCG
open DetChain LibRing LibNewton LibEsymProdL LibTlatSymEsym LibTlatUpClosed LibTlatVseq LibTlatSymTrace

section
variable {V : Type} (K : CRing V)

theorem pw_one_eq (c : V) : LibTlatUpPow.pw K c 1 = c := by
  show K.mul K.one c = c
  lib_ring

/-- **The trace of Sym^m at step 1.** -/
theorem st_step1 (a d : V) (m : Nat) : st K a d m 1 = tseq K a d (m + 1) := by
  show tseq K (vseq K a d 1) (LibTlatUpPow.pw K d 1) (m + 1) = _
  rw [show vseq K a d 1 = a from rfl, pw_one_eq K d]

/-- **The trace of a tensor product, decomposed.** -/
theorem tensor_cg (al be : V) (n r : Nat) :
    esym K (prodList K (rts K al be (n + r) 0) (rts K al be n 0)) 1
      = LibTlatVcomp.ssum K (fun j => K.mul (LibTlatUpPow.pw K (K.mul al be) j)
          (tseq K (K.add al be) (K.mul al be) (r + 2 * (n - j) + 1))) n := by
  have h := LibTlatSymCG.st_cg K (K.add al be) (K.mul al be) r 1 n
  rw [st_step1 K (K.add al be) (K.mul al be) (n + r), st_step1 K (K.add al be) (K.mul al be) n] at h
  rw [LibEsymProdL.esym1_prod K (rts K al be (n + r) 0) (rts K al be n 0),
    LibEsymProdTop.esym1_rts K al be (n + r), LibEsymProdTop.esym1_rts K al be n, h]
  refine LibTlatSymCG.ssum_congr K n _ _ (fun j => ?_)
  rw [st_step1 K (K.add al be) (K.mul al be) (r + 2 * (n - j)), pw_one_eq K (K.mul al be)]

/-- **The case n = 1: fusion with the standard parameter.** -/
theorem tensor_std (al be : V) (r : Nat) :
    esym K (prodList K (rts K al be (1 + r) 0) (rts K al be 1 0)) 1
      = K.add (tseq K (K.add al be) (K.mul al be) (r + 3))
        (K.mul (K.mul al be) (tseq K (K.add al be) (K.mul al be) (r + 1))) := by
  rw [tensor_cg K al be 1 r]
  show K.add (K.mul (LibTlatUpPow.pw K (K.mul al be) 0)
      (tseq K (K.add al be) (K.mul al be) (r + 2 * (1 - 0) + 1)))
      (K.mul (LibTlatUpPow.pw K (K.mul al be) 1)
        (tseq K (K.add al be) (K.mul al be) (r + 2 * (1 - 1) + 1))) = _
  rw [pw_one_eq K (K.mul al be), show r + 2 * (1 - 0) + 1 = r + 3 from rfl,
    show r + 2 * (1 - 1) + 1 = r + 1 from rfl]
  show K.add (K.mul K.one (tseq K (K.add al be) (K.mul al be) (r + 3))) _ = _
  lib_ring
end

end LibEsymTensorCG

#print axioms LibEsymTensorCG.pw_one_eq
#print axioms LibEsymTensorCG.st_step1
#print axioms LibEsymTensorCG.tensor_cg
#print axioms LibEsymTensorCG.tensor_std
