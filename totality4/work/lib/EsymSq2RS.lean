/-
  lib/EsymSq2RS.lean — T46 shared library: symmetric and exterior squares of the Rankin-Selberg product
  Sym^(m+1)[a,b] ⊗ Sym^(n+1)[c,d] in closed form (permutations of root lists):
    sym2_rs   Sym^2 ~ pl_(a,b)(m+1) ⊗ pl_(c,d)(n+1) ⊕ (ab·pl_(a,b) m) ⊗ (cd·pl_(c,d) n)
    alt2_rs   Lambda^2 ~ pl_(a,b)(m+1) ⊗ (cd·pl_(c,d) n) ⊕ (ab·pl_(a,b) m) ⊗ pl_(c,d)(n+1)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymSq2Tensor
import lib.EsymAlt2Perm2

namespace LibEsymSq2RS
open DetChain LibRing LibTlatSymEsym LibEsymSym2Alt2 LibEsymProdL LibEsymPermCG LibEsymPlethClosed
  LibEsymSq2Tensor LibEsymSym2Perm LibEsymAlt2Perm2

section
variable {V : Type} (K : CRing V) (a b c d : V)

theorem prod_perm2 {A A' B B' : List V} (hA : List.Perm A A') (hB : List.Perm B B') :
    List.Perm (prodList K A B) (prodList K A' B') :=
  List.Perm.trans (prod_perm_left K B hA) (prod_perm_right K hB A')

/-- **Sym^2 of Sym^(m+1) ⊗ Sym^(n+1) in closed form.** -/
theorem sym2_rs (m n : Nat) :
    List.Perm (sym2L K (prodList K (rts K a b (m + 1) 0) (rts K c d (n + 1) 0)))
      (prodList K (pl K a b (m + 1)) (pl K c d (n + 1))
        ++ prodList K ((pl K a b m).map (K.mul (K.mul a b))) ((pl K c d n).map (K.mul (K.mul c d)))) :=
  List.Perm.trans (sym2_tensor K _ _)
    (List.Perm.trans (perm_app_right' _ (prod_perm2 K (sym2_perm K a b (m + 1)) (sym2_perm K c d (n + 1))))
      (perm_app_left' _ (prod_perm2 K (alt2_perm K a b m) (alt2_perm K c d n))))

/-- **Lambda^2 of Sym^(m+1) ⊗ Sym^(n+1) in closed form.** -/
theorem alt2_rs (m n : Nat) :
    List.Perm (alt2L K (prodList K (rts K a b (m + 1) 0) (rts K c d (n + 1) 0)))
      (prodList K (pl K a b (m + 1)) ((pl K c d n).map (K.mul (K.mul c d)))
        ++ prodList K ((pl K a b m).map (K.mul (K.mul a b))) (pl K c d (n + 1))) :=
  List.Perm.trans (alt2_tensor K _ _)
    (List.Perm.trans (perm_app_right' _ (prod_perm2 K (sym2_perm K a b (m + 1)) (alt2_perm K c d n)))
      (perm_app_left' _ (prod_perm2 K (alt2_perm K a b m) (sym2_perm K c d (n + 1)))))
end

end LibEsymSq2RS

#print axioms LibEsymSq2RS.prod_perm2
#print axioms LibEsymSq2RS.sym2_rs
#print axioms LibEsymSq2RS.alt2_rs
