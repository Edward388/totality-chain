/-
  lib/EsymAltKFE.lean — T46 shared library: exterior powers in the language of altk, and their functional equation.
    altk_alt2_app   Lambda^2 (A ⊕ B) ~ Lambda^2 A ⊕ (A ⊗ B) ⊕ Lambda^2 B             (altk form of EsymSq2App)
    altk_gl2x2      Lambda^2 ([a,b] ⊗ [c,d]) ~ Sym^2[a,b] · cd ⊕ ab · Sym^2[c,d]       (altk form of EsymGL2x2Sq)
    ln_len          ln L = L.length
    altk_fe         for paired root lists (constant c) and C(n,k) = i + r:
                    e_i(Lambda^k L') · det(Lambda^k L) = (c^k)^i · e_r(Lambda^k L)
                    (the functional equation relating Lambda^k pi and Lambda^k of the contragredient)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymAltKPerm
import lib.EsymAltKLen
import lib.EsymSq2App
import lib.EsymGL2x2Sq

namespace LibEsymAltKFE
open DetChain LibRing LibNewton LibEsymProdL LibEsymSym2Alt2 LibEsymAltK LibEsymSymDet LibBinom

section
variable {V : Type} (K : CRing V)

theorem altk_alt2_app (A B : List V) :
    List.Perm (altk K (A ++ B) 2) (alt2L K A ++ (prodList K A B ++ alt2L K B)) :=
  List.Perm.trans (altk_two K (A ++ B)) (LibEsymSq2App.alt2_app K B A)

theorem altk_gl2x2 (a b c d : V) : List.Perm (altk K (prodList K [a, b] [c, d]) 2)
    ((sym2L K [a, b]).map (fun x => K.mul x (K.mul c d)) ++ (sym2L K [c, d]).map (K.mul (K.mul a b))) :=
  List.Perm.trans (altk_two K _) (LibEsymGL2x2Sq.alt2_gl2x2 K a b c d)

theorem ln_len : ∀ L : List V, ln L = L.length
  | [] => rfl
  | _ :: L => by show ln L + 1 = L.length + 1; rw [ln_len L]

/-- **Functional equation of Lambda^k.** -/
theorem altk_fe (c : V) (L L' : List V) (k i r : Nat) (h : C (ln L) k = i + r)
    (hp : LibEsymDual.paired K c L L') :
    K.mul (esym K (altk K L' k) i) (LibNewtonLast.pr K (altk K L k))
      = K.mul (LibTlatUpPow.pw K (LibTlatUpPow.pw K c k) i) (esym K (altk K L k) r) := by
  have hl : (altk K L k).length = i + r := by
    rw [← ln_len, LibEsymAltKLen.ln_altk]; exact h
  exact LibEsymDual.esym_dual K _ i r _ _ (LibEsymAltKPerm.altk_paired K c L L' k hp) hl
end

end LibEsymAltKFE

#print axioms LibEsymAltKFE.altk_alt2_app
#print axioms LibEsymAltKFE.altk_gl2x2
#print axioms LibEsymAltKFE.ln_len
#print axioms LibEsymAltKFE.altk_fe
