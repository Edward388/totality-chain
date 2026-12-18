/-
  lib/EsymGL3Alt2.lean — T46 shared library: the exterior square of GL3 is the contragredient twisted by det.
    alt2_gl3          Lambda^2 [a,b,c] = [ab, ac, bc]          (with the unit factors of altk)
    alt2_gl3_paired   Lambda^2 [a,b,c] is paired with [c, b, a], constant abc
    alt2_gl3_fe       e_i([a,b,c]) · det(Lambda^2) = (abc)^i · e_(3-i)(Lambda^2 [a,b,c])   (i + r = 3)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymAltKTop
import lib.EsymRevL

namespace LibEsymGL3Alt2
open DetChain LibRing LibNewton LibEsymAltK LibEsymDual LibEsymSymDet

section
variable {V : Type} (K : CRing V) (a b c : V)

theorem alt2_gl3 : altk K [a, b, c] 2
    = [K.mul a (K.mul b K.one), K.mul a (K.mul c K.one), K.mul b (K.mul c K.one)] := rfl

theorem alt2_gl3_paired : paired K (K.mul a (K.mul b (K.mul c K.one))) (altk K [a, b, c] 2) [c, b, a] :=
  LibEsymAltKTop.altk_sub_top K [b, c] a

/-- **Functional equation: Lambda^2 GL3 = det ⊗ contragredient.** -/
theorem alt2_gl3_fe (i r : Nat) (h : 3 = i + r) :
    K.mul (esym K [a, b, c] i) (LibNewtonLast.pr K (altk K [a, b, c] 2))
      = K.mul (LibTlatUpPow.pw K (K.mul a (K.mul b (K.mul c K.one))) i) (esym K (altk K [a, b, c] 2) r) := by
  rw [← LibEsymRevL.esym_rv K [a, b, c] i]
  exact esym_dual K _ i r _ [c, b, a] (alt2_gl3_paired K a b c) h
end

end LibEsymGL3Alt2

#print axioms LibEsymGL3Alt2.alt2_gl3
#print axioms LibEsymGL3Alt2.alt2_gl3_paired
#print axioms LibEsymGL3Alt2.alt2_gl3_fe
