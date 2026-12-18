/-
  lib/EsymSymDetTop.lean — T46 shared library: the top elementary symmetric sum is the product of the roots, and
  the sums above the top vanish; hence the top coefficient of the Sym^n local factor.
    esym_big     e_(ln L + j + 1)(L) = 0
    esym_top     e_(ln L)(L) = prd L
    esym_top_rts e_(n+1)(Sym^n roots) = (ab)^(n(n+1)/2)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymSymDet

namespace LibEsymSymDetTop
open DetChain LibRing LibNewton LibTlatSymEsym LibEsymSymDet

section
variable {V : Type} (K : CRing V)

theorem esym_big : ∀ (L : List V) (j : Nat), esym K L (ln L + j + 1) = K.zero
  | [], j => by show esym K [] (0 + j + 1) = K.zero; rw [show 0 + j + 1 = j + 1 from by lib_nat]; rfl
  | x :: L, j => by
    rw [show ln (x :: L) + j + 1 = (ln L + j + 1) + 1 from by show ln L + 1 + j + 1 = _; lib_nat, esym_cons]
    show K.add (esym K L (ln L + j + 1 + 1)) (K.mul x (esym K L (ln L + j + 1))) = K.zero
    rw [show ln L + j + 1 + 1 = ln L + (j + 1) + 1 from by lib_nat, esym_big L (j + 1), esym_big L j]
    lib_ring

/-- **The top elementary symmetric sum is the product of the roots.** -/
theorem esym_top : ∀ L : List V, esym K L (ln L) = prd K L
  | [] => rfl
  | x :: L => by
    show esym K (x :: L) (ln L + 1) = K.mul x (prd K L)
    rw [esym_cons]
    show K.add (esym K L (ln L + 1)) (K.mul x (esym K L (ln L))) = _
    rw [show ln L + 1 = ln L + 0 + 1 from rfl, esym_big K L 0, esym_top L]
    lib_ring

theorem esym_top_rts (a b : V) (n : Nat) :
    esym K (rts K a b n 0) (n + 1) = LibTlatUpPow.pw K (K.mul a b) (tri n) := by
  rw [← ln_rts K a b n 0, esym_top, prd_rts]
end

end LibEsymSymDetTop

#print axioms LibEsymSymDetTop.esym_big
#print axioms LibEsymSymDetTop.esym_top
#print axioms LibEsymSymDetTop.esym_top_rts
