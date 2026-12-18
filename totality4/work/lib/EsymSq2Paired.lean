/-
  lib/EsymSq2Paired.lean — T46 shared library: the symmetric and exterior squares preserve pairings,
    paired c L L'  ⇒  paired (c c) (Sym^2 L) (Sym^2 L')  and  paired (c c) (Lambda^2 L) (Lambda^2 L'),
  so Sym^2 and Lambda^2 of any self-dual-up-to-twist root list satisfy a functional equation.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymSym2Alt2
import lib.EsymProdFE

namespace LibEsymSq2Paired
open DetChain LibRing LibEsymDual LibEsymSym2Alt2

section
variable {V : Type} (K : CRing V)

theorem sym2_paired (c : V) : ∀ (L L' : List V), paired K c L L' → paired K (K.mul c c) (sym2L K L) (sym2L K L')
  | [], [], _ => trivial
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | x :: L, x' :: L', h => by
    refine And.intro ?_ ?_
    · show K.mul (K.mul x x) (K.mul x' x') = K.mul c c
      rw [← h.1]; lib_ring
    · exact LibEsymProdFE.paired_append K _ _ _ _ _ (LibEsymProdFE.paired_map K c c x x' h.1 L L' h.2)
        (sym2_paired c L L' h.2)

theorem alt2_paired (c : V) : ∀ (L L' : List V), paired K c L L' → paired K (K.mul c c) (alt2L K L) (alt2L K L')
  | [], [], _ => trivial
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | x :: L, x' :: L', h =>
    LibEsymProdFE.paired_append K _ _ _ _ _ (LibEsymProdFE.paired_map K c c x x' h.1 L L' h.2)
      (alt2_paired c L L' h.2)
end

end LibEsymSq2Paired

#print axioms LibEsymSq2Paired.sym2_paired
#print axioms LibEsymSq2Paired.alt2_paired
