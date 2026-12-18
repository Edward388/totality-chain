/-
  lib/EsymGL4Alt2.lean — T46 shared library: the exterior square of GL4 on Satake roots [a, b, c, d].
    alt2_gl4          Lambda^2 [a,b,c,d] = [ab, ac, ad, bc, bd, cd]   (with the unit factors of altk)
    rev_perm          a list is a permutation of its reverse
    alt2_gl4_paired   Lambda^2 [a,b,c,d] is paired with its own reverse, constant abcd
                      (the GL6 parameter of Lambda^2 GL4 is self-dual up to the central character)
    alt2_gl4_pr       the product of the six roots is (abcd)^3
    alt2_gl4_fe       e_k(Lambda^2) · (abcd)^3 = (abcd)^k e_(6-k)(Lambda^2)   (functional equation, k + r = 6)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymAltKDual
import lib.SymPerm

namespace LibEsymGL4Alt2
open DetChain LibRing LibNewton LibEsymPermCG LibEsymAltK LibEsymDual

section
variable {V : Type} (K : CRing V) (a b c d : V)

theorem alt2_gl4 : altk K [a, b, c, d] 2
    = [K.mul a (K.mul b K.one), K.mul a (K.mul c K.one), K.mul a (K.mul d K.one),
       K.mul b (K.mul c K.one), K.mul b (K.mul d K.one), K.mul c (K.mul d K.one)] := rfl

theorem rev_aux : ∀ (l acc : List V), List.Perm (List.reverseAux l acc) (l ++ acc)
  | [], acc => perm_refl' acc
  | x :: l, acc => List.Perm.trans (rev_aux l (x :: acc)) (List.Perm.symm (perm_middle' x acc l))

theorem rev_perm (l : List V) : List.Perm l.reverse l := by
  have h := rev_aux l []
  rw [LibEsymProdAlg.app_nil'] at h
  exact h

theorem alt2_gl4_paired :
    paired K (K.mul (K.mul a b) (K.mul c d)) (altk K [a, b, c, d] 2) (altk K [a, b, c, d] 2).reverse := by
  rw [alt2_gl4]
  exact ⟨by lib_ring, by lib_ring, by lib_ring, by lib_ring, by lib_ring, by lib_ring, trivial⟩

theorem alt2_gl4_pr : LibNewtonLast.pr K (altk K [a, b, c, d] 2)
    = K.mul (K.mul (K.mul a b) (K.mul c d)) (K.mul (K.mul (K.mul a b) (K.mul c d)) (K.mul (K.mul a b) (K.mul c d))) := by
  rw [alt2_gl4]
  show K.mul (K.mul a (K.mul b K.one)) (K.mul (K.mul a (K.mul c K.one)) (K.mul (K.mul a (K.mul d K.one))
    (K.mul (K.mul b (K.mul c K.one)) (K.mul (K.mul b (K.mul d K.one)) (K.mul (K.mul c (K.mul d K.one)) K.one))))) = _
  lib_ring

/-- **Functional equation of the exterior square of GL4.** -/
theorem alt2_gl4_fe (k r : Nat) (h : 6 = k + r) :
    K.mul (esym K (altk K [a, b, c, d] 2) k) (LibNewtonLast.pr K (altk K [a, b, c, d] 2))
      = K.mul (LibTlatUpPow.pw K (K.mul (K.mul a b) (K.mul c d)) k) (esym K (altk K [a, b, c, d] 2) r) := by
  rw [← LibSymPerm.esym_perm K (rev_perm (altk K [a, b, c, d] 2)) k]
  exact LibEsymDual.esym_dual K _ k r _ _ (alt2_gl4_paired K a b c d) h
end

end LibEsymGL4Alt2

#print axioms LibEsymGL4Alt2.alt2_gl4
#print axioms LibEsymGL4Alt2.rev_aux
#print axioms LibEsymGL4Alt2.rev_perm
#print axioms LibEsymGL4Alt2.alt2_gl4_paired
#print axioms LibEsymGL4Alt2.alt2_gl4_pr
#print axioms LibEsymGL4Alt2.alt2_gl4_fe
