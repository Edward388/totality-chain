/-
  lang/PDStep — SC_MAP step S4d (Poincaré duality by Mayer–Vietoris induction): one step of the induction. For
  closed complexes A, B with C = A ∩ B, U = A ∪ B and V ⊆ C closed, the cap products with chains γ_A on A, γ_B on
  B, γ_A + γ_B on U and γ_I, γ_I′ on C (γ_I pairing as sg(p+1) ∂γ_A, γ_I′ as sg(p+2) ∂γ_A) form the ladder
      H^(p+1)(A) ⊕ H^(p+1)(B) → H^(p+1)(C) → H^(p+2)(U) → H^(p+2)(A) ⊕ H^(p+2)(B) → H^(p+2)(C)
      H(A,C) ⊕ H(B,C)          → H(C,V)     → H(U,V)     → H(A,C) ⊕ H(B,C)          → H(C,V)
  over the Mayer–Vietoris row (lang/MVRow) and the dual row (lang/PDSplit.row_inc, row_quo, row_bdy). Its squares
  are lang/PDLadderD.sq_dif, lang/PDLadderC.sq_cnt (up to the sign sg(p+1), made strict by twisting the next three
  vertical maps, lang/PDSign.comm_sgn, lang/PDSign2.comm_sgn2) and lang/PDLadderR.sq_res. The five lemma
  (MVRow.mv_five) then gives: if the cap products on A ⊔ B and on C are isomorphisms on classes, so is the cap
  product with γ_A + γ_B on (U, V) (pd_step; the twist is undone by PDSign2.mono_unsgn, epi_unsgn).
    deg_eq, cvt, pd_step
  Lean 4 core plus lang/PDLadderC, lang/PDSign2, lib/Semi (lib_nat); proofs by hand, no axioms.
-/
import lang.PDLadderC
import lang.PDSign2
import lib.Semi

namespace PDStep

open DetChain LibRing LibSum SimpCup SimpCob MVGlue MVExact LibSimpCap MVCap FiveLemF PDLoc PDRel PDSplit PDCapRel

theorem deg_eq (p q : Nat) : p + 1 + (q + 1 + 1 + 1) = p + 1 + 1 + (q + 1 + 1) := by lib_nat

section
variable {R : Type} (K : CRing R)

/-- the support condition at the degree of the first square. -/
theorem cvt (X : List Nat → Bool) (γ : Chn R) (p q : Nat) (h : SuppIn X (bdc K (p + 1 + 1 + (q + 1 + 1)) γ)) :
    SuppIn X (bdc K (p + 1 + (q + 1 + 1 + 1)) γ) := by
  rw [deg_eq p q]
  exact h

/-- **one Mayer–Vietoris step of Poincaré duality**: isomorphisms on A ⊔ B and C give one on (A ∪ B, V). -/
theorem pd_step (A B V : List Nat → Bool) (cA : Closed A) (cB : Closed B) (cI : Closed (inter A B))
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
    (h1 : Epi (homProd (capR K A (inter A B) cA cI p (q + 1 + 1) γA hSA (cvt K _ γA p q hbA))
      (capR K B (inter A B) cB cI p (q + 1 + 1) γB hSB (cvt K _ γB p q hbB))))
    (h2 : Mono (capR K (inter A B) V cI cV p (q + 1) γI hSI hbI) ∧ Epi (capR K (inter A B) V cI cV p (q + 1) γI hSI hbI))
    (h4 : Mono (homProd (capR K A (inter A B) cA cI (p + 1) (q + 1) γA hSA hbA)
        (capR K B (inter A B) cB cI (p + 1) (q + 1) γB hSB hbB)) ∧
      Epi (homProd (capR K A (inter A B) cA cI (p + 1) (q + 1) γA hSA hbA)
        (capR K B (inter A B) cB cI (p + 1) (q + 1) γB hSB hbB)))
    (h5 : Mono (capR K (inter A B) V cI cV (p + 1) q γI' hSI' hbI')) :
    Mono (capR K (union A B) V cU cV (p + 1) (q + 1) (γA ++ γB) hSU hbU) ∧
      Epi (capR K (union A B) V cU cV (p + 1) (q + 1) (γA ++ γB) hSU hbU) := by
  have hIc : ∀ φ ψ : List Nat → R, ev K ψ (capc K (p + 1) φ γI)
      = K.mul (sg K (p + 1)) (ev K ψ (capc K (p + 1) φ (bdc K (p + 1 + (q + 1 + 1 + 1)) γA))) := fun φ ψ => by
    rw [deg_eq p q]
    exact hI φ ψ
  have s1 := PDLadderD.sq_dif K A B V cA cB cI cV hV p (q + 1) γA γB γI hSA hSB hSI (cvt K _ γA p q hbA)
    (cvt K _ γB p q hbB) hbI (cvt K _ (γA ++ γB) p q hbU) hIc
  have s2 := PDSign.comm_sgn (MVRow.cnt K A B cA cB (p + 1)) (capR K (inter A B) V cI cV p (q + 1) γI hSI hbI)
    (capR K (union A B) V cU cV (p + 1) (q + 1) (γA ++ γB) hSU hbU) (inc K (union A B) (inter A B) V (c_u A B) (q + 1 + 1))
    (p + 1) (fun χ hχ => PDLadderC.sq_cnt K A B V cA cB cI cU cV p (q + 1) γA γB γI hSA hSB hSI hSU hbA hbI hbU hI χ hχ)
  have s3 := PDSign2.comm_sgn2 _ _ _ _ (p + 1)
    (PDLadderR.sq_res K A B V cA cB cU cV cI hV (p + 1) (q + 1) γA γB hSA hSB hSU hbA hbB hbU)
  have s4 := PDSign2.comm_sgn2 _ _ _ _ (p + 1)
    (PDLadderD.sq_dif K A B V cA cB cI cV hV (p + 1) q γA γB γI' hSA hSB hSI' hbA hbB hbI' hbU hI')
  have r := MVRow.mv_five K A B cA cB (p + 1) _ _ _ _
    (row_inc K A B V cA cB hV (q + 1 + 1)) (row_quo K A B V cA cB hV (q + 1 + 1)) (row_bdy K A B V cA cB hV (q + 1))
    _ _ _ _ _ s1 s2 s3 s4 h1 h2
    ⟨PDSign.mono_sgn _ h4.1 (p + 1), PDSign.epi_sgn _ h4.2 (p + 1)⟩ (PDSign.mono_sgn _ h5 (p + 1))
  exact ⟨PDSign2.mono_unsgn _ (p + 1) r.1, PDSign2.epi_unsgn _ (p + 1) r.2⟩

end

end PDStep

#print axioms PDStep.deg_eq
#print axioms PDStep.cvt
#print axioms PDStep.pd_step
