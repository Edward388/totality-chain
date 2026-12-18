/-
  lib/EsymSq2Det.lean — T46 shared library: determinants of the symmetric and exterior squares of a root list
  with n = ln L roots:
    prd_sym2    det Sym^2 L = (det L)^(n+1)
    prd_alt2    det Lambda^2 L · det L = (det L)^n          (so det Lambda^2 L = (det L)^(n-1))
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymSymDet
import lib.EsymSym2Alt2

namespace LibEsymSq2Det
open DetChain LibRing LibEsymSym2Alt2 LibEsymSymDet

section
variable {V : Type} (K : CRing V)

theorem prd_sym2 : ∀ L : List V, prd K (sym2L K L) = LibTlatUpPow.pw K (prd K L) (ln L + 1)
  | [] => by show K.one = K.mul K.one K.one; lib_ring
  | x :: L => by
    show K.mul (K.mul x x) (prd K (L.map (K.mul x) ++ sym2L K L))
      = K.mul (LibTlatUpPow.pw K (K.mul x (prd K L)) (ln L + 1)) (K.mul x (prd K L))
    rw [prd_app, prd_map, prd_sym2 L, pw_mul,
      show LibTlatUpPow.pw K x (ln L + 1) = K.mul (LibTlatUpPow.pw K x (ln L)) x from rfl,
      show LibTlatUpPow.pw K (prd K L) (ln L + 1) = K.mul (LibTlatUpPow.pw K (prd K L) (ln L)) (prd K L) from rfl]
    lib_ring

theorem prd_alt2 : ∀ L : List V,
    K.mul (prd K (alt2L K L)) (prd K L) = LibTlatUpPow.pw K (prd K L) (ln L)
  | [] => by show K.mul K.one K.one = K.one; lib_ring
  | x :: L => by
    show K.mul (prd K (L.map (K.mul x) ++ alt2L K L)) (K.mul x (prd K L))
      = K.mul (LibTlatUpPow.pw K (K.mul x (prd K L)) (ln L)) (K.mul x (prd K L))
    rw [prd_app, prd_map, pw_mul, ← prd_alt2 L]
    lib_ring
end

end LibEsymSq2Det

#print axioms LibEsymSq2Det.prd_sym2
#print axioms LibEsymSq2Det.prd_alt2
