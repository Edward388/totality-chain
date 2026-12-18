/-
  lib/EsymProdTop.lean — T46 shared library: the top coefficient of the tensor-product root list of lib/EsymProdL,
  and the trace of Sym^m tensor Sym^n.
    pr_append    product of an append is the product of the products
    pr_map       product of a scaled list is c^{length} times the product
    pr_prod      product of all pairwise products = (prod L)^{|M|} (prod M)^{|L|}
    esym1_rts    e_1 of the Sym^m root list is t_{m+1}(al + be, al be)        (lib/TlatSymE1)
    esym1_tensor e_1 of the Sym^m tensor Sym^n root list = t_{m+1} t_{n+1}    (the left side of st_cg)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymProdL
import lib.TlatGenFun

namespace LibEsymProdTop
open DetChain LibRing LibNewton LibEsymProdL LibTlatSymEsym LibTlatUpClosed

section
variable {V : Type} (K : CRing V)

theorem pr_append : ∀ (A B : List V),
    LibNewtonLast.pr K (A ++ B) = K.mul (LibNewtonLast.pr K A) (LibNewtonLast.pr K B)
  | [], B => by
    show LibNewtonLast.pr K B = K.mul K.one (LibNewtonLast.pr K B)
    lib_ring
  | x :: A, B => by
    show K.mul x (LibNewtonLast.pr K (A ++ B))
      = K.mul (K.mul x (LibNewtonLast.pr K A)) (LibNewtonLast.pr K B)
    rw [pr_append A B]
    lib_ring

theorem pr_map (c : V) : ∀ L : List V,
    LibNewtonLast.pr K (L.map (K.mul c))
      = K.mul (LibTlatUpPow.pw K c L.length) (LibNewtonLast.pr K L)
  | [] => by
    show K.one = K.mul K.one K.one
    lib_ring
  | x :: L => by
    show K.mul (K.mul c x) (LibNewtonLast.pr K (L.map (K.mul c)))
      = K.mul (K.mul (LibTlatUpPow.pw K c L.length) c) (K.mul x (LibNewtonLast.pr K L))
    rw [pr_map c L]
    lib_ring

/-- **The product of all pairwise products.** -/
theorem pr_prod : ∀ (L M : List V),
    LibNewtonLast.pr K (prodList K L M)
      = K.mul (LibTlatUpPow.pw K (LibNewtonLast.pr K L) M.length)
        (LibTlatUpPow.pw K (LibNewtonLast.pr K M) L.length)
  | [], M => by
    show K.one = K.mul (LibTlatUpPow.pw K K.one M.length) K.one
    rw [LibTlatGenFun.pw_one K M.length]
    lib_ring
  | x :: L, M => by
    show LibNewtonLast.pr K (M.map (K.mul x) ++ prodList K L M)
      = K.mul (LibTlatUpPow.pw K (K.mul x (LibNewtonLast.pr K L)) M.length)
        (K.mul (LibTlatUpPow.pw K (LibNewtonLast.pr K M) L.length) (LibNewtonLast.pr K M))
    rw [pr_append K (M.map (K.mul x)) (prodList K L M), pr_map K x M, pr_prod L M,
      LibTlatUpPowMix.pw_mul K x (LibNewtonLast.pr K L) M.length]
    lib_ring

/-- **e_1 of the Sym^m root list.** -/
theorem esym1_rts (al be : V) (m : Nat) :
    esym K (rts K al be m 0) 1 = tseq K (K.add al be) (K.mul al be) (m + 1) :=
  LibTlatSymE1.esym_rts_t K al be m

/-- **The trace of Sym^m tensor Sym^n.** -/
theorem esym1_tensor (al be : V) (m n : Nat) :
    esym K (prodList K (rts K al be m 0) (rts K al be n 0)) 1
      = K.mul (tseq K (K.add al be) (K.mul al be) (m + 1))
        (tseq K (K.add al be) (K.mul al be) (n + 1)) := by
  rw [esym1_prod K (rts K al be m 0) (rts K al be n 0), esym1_rts K al be m, esym1_rts K al be n]
end

end LibEsymProdTop

#print axioms LibEsymProdTop.pr_append
#print axioms LibEsymProdTop.pr_map
#print axioms LibEsymProdTop.pr_prod
#print axioms LibEsymProdTop.esym1_rts
#print axioms LibEsymProdTop.esym1_tensor
