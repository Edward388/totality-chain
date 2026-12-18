/-
  lang/PDStepC — SC_MAP step S4d: the Mayer–Vietoris step of Poincaré duality (lang/PDStep.pd_step) with the
  isomorphisms on A and on B given separately: a direct sum of maps injective (surjective) on classes is so
  (lang/FiveLemF.mono_prod, epi_prod), so cap products that are isomorphisms on A, on B and on A ∩ B give one on
  (A ∪ B, V) (pd_step_c), the form used in the induction on the number of simplices.
    pd_step_c
  Lean 4 core plus lang/PDStep; proofs by hand, no axioms.
-/
import lang.PDStep

namespace PDStepC


open DetChain LibRing LibSum SimpCup SimpCob MVGlue MVExact LibSimpCap MVCap FiveLemF PDLoc PDRel PDSplit PDCapRel

section
variable {R : Type} (K : CRing R)

/-- **one Mayer–Vietoris step with the isomorphisms on A and on B given separately.** -/
theorem pd_step_c (A B V : List Nat → Bool) (cA : Closed A) (cB : Closed B) (cI : Closed (inter A B))
    (cU : Closed (union A B)) (cV : Closed V) (hV : ∀ σ, V σ = true → inter A B σ = true) (p q : Nat)
    (γA γB γI γI' : Chn R) (hSA : SuppIn A γA) (hSB : SuppIn B γB) (hSI : SuppIn (inter A B) γI)
    (hSI' : SuppIn (inter A B) γI') (hSU : SuppIn (union A B) (γA ++ γB))
    (hbA : SuppIn (inter A B) (bdc K (p + 1 + 1 + (q + 1 + 1)) γA))
    (hbB : SuppIn (inter A B) (bdc K (p + 1 + 1 + (q + 1 + 1)) γB))
    (hbI : SuppIn V (bdc K (p + 1 + (q + 1 + 1)) γI)) (hbI' : SuppIn V (bdc K (p + 1 + 1 + (q + 1)) γI'))
    (hbU : SuppIn V (bdc K (p + 1 + 1 + (q + 1 + 1)) (γA ++ γB)))
    (hI : ∀ φ ψ : List Nat → R, ev K ψ (capc K (p + 1) φ γI)
      = K.mul (sg K (p + 1)) (ev K ψ (capc K (p + 1) φ (bdc K (p + 1 + 1 + (q + 1 + 1)) γA))))
    (hI' : ∀ φ ψ : List Nat → R, ev K ψ (capc K (p + 1 + 1) φ γI')
      = K.mul (sg K (p + 1 + 1)) (ev K ψ (capc K (p + 1 + 1) φ (bdc K (p + 1 + 1 + (q + 1 + 1)) γA))))
    (h1A : Epi (capR K A (inter A B) cA cI p (q + 1 + 1) γA hSA (PDStep.cvt K _ γA p q hbA))) (h1B : Epi (capR K B (inter A B) cB cI p (q + 1 + 1) γB hSB (PDStep.cvt K _ γB p q hbB)))
    (h2 : Mono (capR K (inter A B) V cI cV p (q + 1) γI hSI hbI) ∧ Epi (capR K (inter A B) V cI cV p (q + 1) γI hSI hbI))
    (h4A : Mono (capR K A (inter A B) cA cI (p + 1) (q + 1) γA hSA hbA) ∧ Epi (capR K A (inter A B) cA cI (p + 1) (q + 1) γA hSA hbA))
    (h4B : Mono (capR K B (inter A B) cB cI (p + 1) (q + 1) γB hSB hbB) ∧ Epi (capR K B (inter A B) cB cI (p + 1) (q + 1) γB hSB hbB))
    (h5 : Mono (capR K (inter A B) V cI cV (p + 1) q γI' hSI' hbI')) :
    Mono (capR K (union A B) V cU cV (p + 1) (q + 1) (γA ++ γB) hSU hbU) ∧
      Epi (capR K (union A B) V cU cV (p + 1) (q + 1) (γA ++ γB) hSU hbU) :=
  PDStep.pd_step K A B V cA cB cI cU cV hV p q γA γB γI γI' hSA hSB hSI hSI' hSU hbA hbB hbI hbI' hbU hI hI'
    (epi_prod _ _ h1A h1B) h2 ⟨mono_prod _ _ h4A.1 h4B.1, epi_prod _ _ h4A.2 h4B.2⟩ h5

end

end PDStepC

#print axioms PDStepC.pd_step_c
