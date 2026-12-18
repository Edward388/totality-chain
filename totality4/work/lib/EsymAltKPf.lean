/-
  lib/EsymAltKPf.lean — T46 shared library: duality of exterior powers on coefficients and local factors,
  and the exterior square of a tensor product in altk form.
    esym_altk_dual  for paired root lists, ln L = j + k:  (det L)^t e_t(Lambda^k L') = (c^k)^t e_t(Lambda^j L)
    pf_altk_dual    the same for the local-factor coefficients pf (coefficients of Π(1 − x T))
    altk_tensor2    Lambda^2 (A ⊗ B) ~ Sym^2 A ⊗ Lambda^2 B ⊕ Lambda^2 A ⊗ Sym^2 B
    ln_gl2x3        Lambda^2 of the 2 · 3 = 6 roots of GL2 × GL3 has C(6, 2) = 15 roots
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymAltKMisc
import lib.EsymAltKLoc
import lib.EsymSq2Tensor

namespace LibEsymAltKPf
open DetChain LibRing LibNewton LibEsymProdL LibEsymSym2Alt2 LibEsymAltK LibEsymSymDet LibEsymDual LibBinom
  LibEsymLocalFac

section
variable {V : Type} (K : CRing V)

/-- **Duality of exterior powers on coefficients.** -/
theorem esym_altk_dual (c : V) (L L' : List V) (k j t : Nat) (hn : ln L = j + k) (hp : paired K c L L') :
    K.mul (LibTlatUpPow.pw K (prd K L) t) (esym K (altk K L' k) t)
      = K.mul (LibTlatUpPow.pw K (LibTlatUpPow.pw K c k) t) (esym K (altk K L j) t) := by
  rw [← LibTlatSymScale.esym_map_scale, ← LibTlatSymScale.esym_map_scale]
  exact LibSymPerm.esym_perm K (LibEsymAltKDual.altk_dual K c L L' k j hn hp) t

/-- **Duality of exterior powers on local-factor coefficients.** -/
theorem pf_altk_dual (c : V) (L L' : List V) (k j t : Nat) (hn : ln L = j + k) (hp : paired K c L L') :
    K.mul (LibTlatUpPow.pw K (prd K L) t) (pf K (altk K L' k) t)
      = K.mul (LibTlatUpPow.pw K (LibTlatUpPow.pw K c k) t) (pf K (altk K L j) t) := by
  rw [pf_val, pf_val]
  have h := esym_altk_dual K c L L' k j t hn hp
  show K.mul (LibTlatUpPow.pw K (prd K L) t)
      (K.mul (LibTlatUpPow.pw K (K.neg K.one) t) (esym K (altk K L' k) t)) = _
  rw [show K.mul (LibTlatUpPow.pw K (prd K L) t)
      (K.mul (LibTlatUpPow.pw K (K.neg K.one) t) (esym K (altk K L' k) t))
      = K.mul (LibTlatUpPow.pw K (K.neg K.one) t)
          (K.mul (LibTlatUpPow.pw K (prd K L) t) (esym K (altk K L' k) t)) from by lib_ring, h]
  lib_ring

/-- **Lambda^2 of a tensor product.** -/
theorem altk_tensor2 (A B : List V) : List.Perm (altk K (prodList K A B) 2)
    (prodList K (sym2L K A) (alt2L K B) ++ prodList K (alt2L K A) (sym2L K B)) :=
  List.Perm.trans (altk_two K _) (LibEsymSq2Tensor.alt2_tensor K B A)

theorem ln_gl2x3 (a b x y z : V) : ln (altk K (prodList K [a, b] [x, y, z]) 2) = 15 := by
  rw [LibEsymAltKLen.ln_altk]
  rfl
end

end LibEsymAltKPf

#print axioms LibEsymAltKPf.esym_altk_dual
#print axioms LibEsymAltKPf.pf_altk_dual
#print axioms LibEsymAltKPf.altk_tensor2
#print axioms LibEsymAltKPf.ln_gl2x3
