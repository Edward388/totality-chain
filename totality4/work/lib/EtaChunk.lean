/-
  lib/EtaChunk.lean — T46 shared library (G2111): chunked evaluation of LibEtaQuotL list products, so a long factor list
  is checked by several small kernel computations instead of one large one (gen_eta --chunk).

    prodGL_append   prodGL T a (l₁ ++ l₂) = prodGL T (prodGL T a l₁) l₂
    prodGL_chain    prodGL T a l₁ = m, prodGL T m l₂ = m'  ⇒  prodGL T a (l₁ ++ l₂) = m'
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EtaQuotL

namespace LibEtaChunk
open LibEtaQuotL

theorem prodGL_append (T : Nat) : ∀ (l1 l2 : List Fac) (a : List Int), prodGL T a (l1 ++ l2) = prodGL T (prodGL T a l1) l2
  | [], _, _ => rfl
  | f :: l1, l2, a => prodGL_append T l1 l2 (LibConvList.mulT T a (facL T f))

theorem prodGL_chain (T : Nat) (l1 l2 : List Fac) (a m m' : List Int) (h1 : prodGL T a l1 = m) (h2 : prodGL T m l2 = m') :
    prodGL T a (l1 ++ l2) = m' := by
  rw [prodGL_append, h1, h2]

end LibEtaChunk

#print axioms LibEtaChunk.prodGL_append
#print axioms LibEtaChunk.prodGL_chain
