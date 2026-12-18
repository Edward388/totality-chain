/-
  lib/EsymGL2x2Sq.lean — T46 shared library: the squares of the GL2 × GL2 → GL4 tensor product on Satake roots,
    Sym^2([a,b] ⊗ [c,d]) ~ Sym^2[a,b] ⊗ Sym^2[c,d] ⊕ [ab·cd]               (9 + 1 roots)
    Lambda^2([a,b] ⊗ [c,d]) ~ Sym^2[a,b] · cd ⊕ ab · Sym^2[c,d]             (3 + 3 roots)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymSq2Tensor

namespace LibEsymGL2x2Sq
open DetChain LibRing LibEsymProdL LibEsymProdAlg LibEsymPermCG LibEsymSym2Alt2 LibEsymSq2Tensor LibEsymCGAll

section
variable {V : Type} (K : CRing V) (a b c d : V)

theorem alt2_pair : alt2L K [a, b] = [K.mul a b] := rfl

theorem prod_single_r (y : V) : ∀ L : List V, prodList K L [y] = L.map (fun x => K.mul x y)
  | [] => rfl
  | x :: L => by
    show [K.mul x y] ++ prodList K L [y] = K.mul x y :: L.map (fun x => K.mul x y)
    rw [prod_single_r y L]; rfl

theorem sym2_gl2x2 : List.Perm (sym2L K (prodList K [a, b] [c, d]))
    (prodList K (sym2L K [a, b]) (sym2L K [c, d]) ++ [K.mul (K.mul a b) (K.mul c d)]) :=
  sym2_tensor K [c, d] [a, b]

theorem alt2_gl2x2 : List.Perm (alt2L K (prodList K [a, b] [c, d]))
    ((sym2L K [a, b]).map (fun x => K.mul x (K.mul c d)) ++ (sym2L K [c, d]).map (K.mul (K.mul a b))) := by
  refine List.Perm.trans (alt2_tensor K [c, d] [a, b]) ?_
  rw [alt2_pair, alt2_pair, prod_single_r]
  show List.Perm (_ ++ ((sym2L K [c, d]).map (K.mul (K.mul a b)) ++ [])) _
  rw [app_nil']
end

end LibEsymGL2x2Sq

#print axioms LibEsymGL2x2Sq.alt2_pair
#print axioms LibEsymGL2x2Sq.prod_single_r
#print axioms LibEsymGL2x2Sq.sym2_gl2x2
#print axioms LibEsymGL2x2Sq.alt2_gl2x2
