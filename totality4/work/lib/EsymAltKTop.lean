/-
  lib/EsymAltKTop.lean — T46 shared library: Lambda^(n-1) against the reversed list, and twisted pairings.
    altk_sub_top   for n = m + 1 roots: Lambda^m L is paired with rv L, constant det L
                   (each (n-1)-subset times the missing root is det L: Lambda^(n-1) = det ⊗ contragredient)
    altk_gl4_three Lambda^3 [a,b,c,d] paired with [d,c,b,a], constant abcd
    paired_twist   paired c L L'  ⇒  paired (y y' c) (L ⊗ [y]) (L' ⊗ [y'])
    altk_twist_fe  functional equation of Lambda^k of the twisted lists
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymAltKGL2
import lib.EsymAltKSym

namespace LibEsymAltKTop
open DetChain LibRing LibNewton LibEsymProdL LibEsymAltK LibEsymSymDet LibEsymDual LibEsymRevL LibBinom

section
variable {V : Type} (K : CRing V)

/-- **Lambda^(n-1) L is paired with the reversed list, constant det L.** -/
theorem altk_sub_top : ∀ (L : List V) (x : V), paired K (prd K (x :: L)) (altk K (x :: L) (ln L)) (rv (x :: L))
  | [], x => And.intro (show K.mul K.one x = K.mul x K.one from by lib_ring) trivial
  | y :: L, x => by
    show paired K (K.mul x (prd K (y :: L)))
      ((altk K (y :: L) (ln L)).map (K.mul x) ++ altk K (y :: L) (ln (y :: L))) (rv (y :: L) ++ [x])
    rw [altk_top]
    have h1 := LibEsymProdFE.paired_map K (K.mul x K.one) (prd K (y :: L)) x K.one rfl _ _ (altk_sub_top L y)
    rw [LibEsymCGAll.map_one] at h1
    exact LibEsymProdFE.paired_append K _ _ _ _ _
      (LibEsymAltKPerm.paired_c K (show K.mul (K.mul x K.one) (prd K (y :: L)) = K.mul x (prd K (y :: L)) from by
        lib_ring) h1)
      (And.intro (show K.mul (prd K (y :: L)) x = K.mul x (prd K (y :: L)) from by lib_ring) trivial)

theorem altk_gl4_three (a b c d : V) :
    paired K (K.mul a (K.mul b (K.mul c (K.mul d K.one)))) (altk K [a, b, c, d] 3) [d, c, b, a] :=
  altk_sub_top K [b, c, d] a

/-- **Twisting both lists of a pairing by characters.** -/
theorem paired_twist (c y y' : V) (L L' : List V) (h : paired K c L L') :
    paired K (K.mul (K.mul y y') c) (prodList K L [y]) (prodList K L' [y']) := by
  rw [LibEsymGL2x2Sq.prod_single_r, LibEsymGL2x2Sq.prod_single_r, LibEsymAltKGL2.map_mul_r, LibEsymAltKGL2.map_mul_r]
  exact LibEsymProdFE.paired_map K (K.mul y y') c y y' rfl L L' h

/-- **Functional equation of Lambda^k of twisted root lists.** -/
theorem altk_twist_fe (c y y' : V) (L L' : List V) (k i r : Nat) (h : C (ln L) k = i + r)
    (hp : paired K c L L') :
    K.mul (esym K (altk K (prodList K L' [y']) k) i) (LibNewtonLast.pr K (altk K (prodList K L [y]) k))
      = K.mul (LibTlatUpPow.pw K (LibTlatUpPow.pw K (K.mul (K.mul y y') c) k) i)
          (esym K (altk K (prodList K L [y]) k) r) := by
  have hl : C (ln (prodList K L [y])) k = i + r := by
    rw [LibEsymGL2x2Sq.prod_single_r, LibEsymAltKGL2.map_mul_r, ln_map]; exact h
  exact LibEsymAltKFE.altk_fe K _ _ _ k i r hl (paired_twist K c y y' L L' hp)
end

end LibEsymAltKTop

#print axioms LibEsymAltKTop.altk_sub_top
#print axioms LibEsymAltKTop.altk_gl4_three
#print axioms LibEsymAltKTop.paired_twist
#print axioms LibEsymAltKTop.altk_twist_fe
