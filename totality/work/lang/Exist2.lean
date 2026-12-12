/-
  lang/Exist2 — T51 / G4 (b1) at all n, (sw4) existence for vectors of value 2n: **if w̄₂ = g u, x a + u b = 1 and
  N x + N u = 2 m′, then c = −u ā + x b̄ satisfies N c + 1 = m′ · 2 (N a + N b) and w₂ is the second coordinate of
  x (g, h) + (2 b) (0, k) in the j-stable HNF lattice (g, c, m′)** (h = −c̄ ḡ, k = m′ ḡ): the lattice of det m′ N g = n
  containing w with coordinates (x, 2b) (lang/VecExist with m = 2 m′).
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.VecExist

namespace Exist2

open Euc11 (en)
open HermRed (ml cj)
open HermChange (add)

local notation "𝕆" => Ring11.ring11 LibInt.intR

theorem norm2 (x u a b : Int × Int) (m' : Int) (hb : (𝕆).add ((𝕆).mul x a) ((𝕆).mul u b) = (𝕆).one)
    (hm : en x + en u = 2 * m') :
    en (VecExist.cc x u a b) + 1 = m' * (2 * (en a + en b)) := by
  rw [VecExist.norm_rel x u a b hb, hm]
  generalize en a + en b = T
  lib_int

theorem two_m (b g : Int × Int) (m' : Int) :
    ml b (ml (2 * m', 0) (cj g)) = ml (ml (2, 0) b) (ml (m', 0) (cj g)) := by
  rw [JStabAsm.ml_eq, JStabAsm.ml_eq, JStabAsm.ml_eq, JStabAsm.ml_eq, JStabAsm.ml_eq]
  have e : ((2 * m', 0) : Int × Int) = (𝕆).mul (2, 0) (m', 0) :=
    Prod.ext (show 2 * m' = 2 * m' + -((0 * 0 + 0 * 0) + 0 * 0) by lib_int)
      (show (0 : Int) = (2 * 0 + 0 * m') + 0 * 0 by lib_int)
  rw [e]
  lib_ring

theorem in_lattice2 (g x u a b w2 : Int × Int) (m' : Int) (hb : (𝕆).add ((𝕆).mul x a) ((𝕆).mul u b) = (𝕆).one)
    (hw : cj w2 = ml g u) (hm : en x + en u = 2 * m') :
    w2 = add (ml x (HnfUnimod.neg (ml (cj (VecExist.cc x u a b)) (cj g)))) (ml (ml (2, 0) b) (ml (m', 0) (cj g))) := by
  have k := VecExist.in_lattice g x u a b w2 hb hw
  rw [hm, two_m] at k
  exact k

end Exist2

#print axioms Exist2.norm2
#print axioms Exist2.two_m
#print axioms Exist2.in_lattice2
