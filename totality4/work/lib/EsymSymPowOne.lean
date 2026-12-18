/-
  lib/EsymSymPowOne.lean — T46 shared library: Sym^k(L ⊕ 1) = Sym^0 L ⊕ Sym^1 L ⊕ ... ⊕ Sym^k L, and the
  corresponding product of local factors.
    cat g k        g 0 ++ g 1 ++ ... ++ g k
    aux_one        aux 1 g k = cat g k
    symk_one_cons  symk (1 :: L) k = cat (symk L) k
    pf_cat         pf (cat g (k+1)) = pf (cat g k) * pf (g (k+1))
    pf_symk_one    pf (Sym^(k+1)(1 :: L)) = pf (Sym^k(1 :: L)) * pf (Sym^(k+1) L)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymSymPow
import lib.EsymLocalFac

namespace LibEsymSymPowOne
open DetChain LibRing LibNewton LibEsymProdAlg LibEsymCGAll LibEsymSymPow LibEsymLocalFac

section
variable {V : Type} (K : CRing V)

def cat (g : Nat → List V) : Nat → List V
  | 0 => g 0
  | k + 1 => cat g k ++ g (k + 1)

theorem aux_one (g : Nat → List V) : ∀ k, aux K K.one g k = cat g k
  | 0 => rfl
  | k + 1 => by
    show (aux K K.one g k).map (K.mul K.one) ++ g (k + 1) = cat g k ++ g (k + 1)
    rw [map_one, aux_one g k]

/-- **Sym^k(L ⊕ 1) = ⊕_(j ≤ k) Sym^j L.** -/
theorem symk_one_cons (L : List V) (k : Nat) : symk K (K.one :: L) k = cat (symk K L) k :=
  aux_one K (symk K L) k

theorem pf_cat (g : Nat → List V) (k i : Nat) :
    pf K (cat g (k + 1)) i = cv K (pf K (cat g k)) (pf K (g (k + 1))) i :=
  pf_app K _ _ i

/-- **L_p(Sym^(k+1)(L ⊕ 1)) = L_p(Sym^k(L ⊕ 1)) · L_p(Sym^(k+1) L).** -/
theorem pf_symk_one (L : List V) (k i : Nat) :
    pf K (symk K (K.one :: L) (k + 1)) i = cv K (pf K (symk K (K.one :: L) k)) (pf K (symk K L (k + 1))) i := by
  rw [symk_one_cons, symk_one_cons]; exact pf_cat K _ k i
end

end LibEsymSymPowOne

#print axioms LibEsymSymPowOne.aux_one
#print axioms LibEsymSymPowOne.symk_one_cons
#print axioms LibEsymSymPowOne.pf_cat
#print axioms LibEsymSymPowOne.pf_symk_one
