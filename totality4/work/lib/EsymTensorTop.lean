/-
  lib/EsymTensorTop.lean — T46 shared library: size and top coefficient of the Sym^m tensor Sym^n root list, and
  the functional equation of that factor, from lib/EsymProdL, lib/EsymProdTop and lib/EsymProdFE.
    tensor_len   the list has (m+1)(n+1) entries
    tensor_pr    its product is (d^{tri m})^{n+1} (d^{tri n})^{m+1}
    tensor_top   so the top coefficient e_{(m+1)(n+1)} is that product
    tensor_fe    for k + r = (m+1)(n+1): e_k(swapped) (prod) = (d^m d^n)^k e_r
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymTensorCG

namespace LibEsymTensorTop
open DetChain LibRing LibNewton LibEsymProdL LibTlatSymEsym

section
variable {V : Type} (K : CRing V)

theorem tensor_len (al be : V) (m n : Nat) :
    (prodList K (rts K al be m 0) (rts K al be n 0)).length = (m + 1) * (n + 1) := by
  rw [prod_len K (rts K al be m 0) (rts K al be n 0), rts_len K al be m 0, rts_len K al be n 0]

/-- **The product of all the roots of the tensor product.** -/
theorem tensor_pr (al be : V) (m n : Nat) :
    LibNewtonLast.pr K (prodList K (rts K al be m 0) (rts K al be n 0))
      = K.mul (LibTlatUpPow.pw K (LibTlatUpPow.pw K (K.mul al be) (LibTlatSymDual.tri m)) (n + 1))
        (LibTlatUpPow.pw K (LibTlatUpPow.pw K (K.mul al be) (LibTlatSymDual.tri n)) (m + 1)) := by
  rw [LibEsymProdTop.pr_prod K (rts K al be m 0) (rts K al be n 0),
    LibTlatSymEsym.pr_eq K al be m 0, LibTlatSymEsym.pr_eq K al be n 0,
    LibTlatSymDual.pr_val K al be m, LibTlatSymDual.pr_val K al be n,
    rts_len K al be m 0, rts_len K al be n 0]

/-- **The top coefficient of the tensor product.** -/
theorem tensor_top (al be : V) (m n : Nat) :
    esym K (prodList K (rts K al be m 0) (rts K al be n 0)) ((m + 1) * (n + 1))
      = K.mul (LibTlatUpPow.pw K (LibTlatUpPow.pw K (K.mul al be) (LibTlatSymDual.tri m)) (n + 1))
        (LibTlatUpPow.pw K (LibTlatUpPow.pw K (K.mul al be) (LibTlatSymDual.tri n)) (m + 1)) := by
  rw [← tensor_len K al be m n, LibTlatSymEsym.esym_top K (prodList K (rts K al be m 0) (rts K al be n 0)),
    tensor_pr K al be m n]

/-- **The functional equation of the Sym^m tensor Sym^n factor.** -/
theorem tensor_fe (al be : V) (m n k r : Nat) (h : (m + 1) * (n + 1) = k + r) :
    K.mul (esym K (prodList K (rts K be al m 0) (rts K be al n 0)) k)
        (LibNewtonLast.pr K (prodList K (rts K al be m 0) (rts K al be n 0)))
      = K.mul (LibTlatUpPow.pw K (K.mul (LibTlatUpPow.pw K (K.mul al be) m)
          (LibTlatUpPow.pw K (K.mul al be) n)) k)
        (esym K (prodList K (rts K al be m 0) (rts K al be n 0)) r) := by
  have hlen : (prodList K (rts K al be m 0) (rts K al be n 0)).length = k + r := by
    rw [tensor_len K al be m n]; exact h
  exact LibEsymDual.esym_dual K
    (K.mul (LibTlatUpPow.pw K (K.mul al be) m) (LibTlatUpPow.pw K (K.mul al be) n)) k r
    (prodList K (rts K al be m 0) (rts K al be n 0))
    (prodList K (rts K be al m 0) (rts K be al n 0))
    (LibEsymProdFE.paired_rts_prod K al be m n) hlen
end

end LibEsymTensorTop

#print axioms LibEsymTensorTop.tensor_len
#print axioms LibEsymTensorTop.tensor_pr
#print axioms LibEsymTensorTop.tensor_top
#print axioms LibEsymTensorTop.tensor_fe
