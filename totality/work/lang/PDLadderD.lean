/-
  lang/PDLadderD — SC_MAP step S4d (Poincaré duality by Mayer–Vietoris induction): the square of the duality
  ladder at the difference map. The cochain row sends (φ_A, φ_B) to φ_A − φ_B on A ∩ B (lang/MVRow.dif); the dual
  row adds relative chains of (A, A ∩ B) and (B, A ∩ B) and takes the boundary into (A ∩ B, V)
  (lang/PDSplit.bdyS). The vertical maps are the cap products with γ_A, γ_B and with a chain γ_I on A ∩ B which
  pairs as sg · ∂γ_A (lang/PDCapRel.capR). By lang/PDCapRel.cob_cap the lower path is
      ψ ↦ sg (⟨ψ, ∂γ_A ∩ φ_A⟩ + ⟨ψ, ∂γ_B ∩ φ_B⟩),
  the upper path is ψ ↦ sg (⟨ψ, ∂γ_A ∩ φ_A⟩ − ⟨ψ, ∂γ_A ∩ φ_B⟩), and their difference
  −sg ⟨ψ, ∂(γ_A + γ_B) ∩ φ_B⟩ only sees ψ on V when ∂(γ_A + γ_B) lies in V, so it is a boundary of (A ∩ B, V)
  (sq_dif). This is the sign −1 at A ∩ B: γ_I = sg · ∂γ_A = −sg · ∂γ_B modulo V.
    ev_cap_bd_app, ev_cap_sub, loc_v, sq_dif
  Lean 4 core plus lang/PDLadderR; proofs by hand (lib_ring), no axioms.
-/
import lang.PDLadderR
import lib.RingTac

namespace PDLadderD

open DetChain LibRing LibSum SimpCup SimpCob MVGlue MVExact LibSimpCap MVCap FiveLemF PDLoc PDRel PDSplit PDCapRel

section
variable {R : Type} (K : CRing R)

/-- ⟨ψ, ∂(γ + γ′) ∩ φ⟩ = ⟨ψ, ∂γ ∩ φ⟩ + ⟨ψ, ∂γ′ ∩ φ⟩. -/
theorem ev_cap_bd_app (p N : Nat) (φ ψ : List Nat → R) (γ γ' : Chn R) :
    ev K ψ (capc K p φ (bdc K N (γ ++ γ')))
      = K.add (ev K ψ (capc K p φ (bdc K N γ))) (ev K ψ (capc K p φ (bdc K N γ'))) := by
  rw [ev_cap, ev_cap, ev_cap, ev_bd, ev_bd, ev_bd, ev_app]

/-- ⟨ψ, γ ∩ (φ − φ′)⟩ = ⟨ψ, γ ∩ φ⟩ − ⟨ψ, γ ∩ φ′⟩. -/
theorem ev_cap_sub (p : Nat) (φ φ' ψ : List Nat → R) (γ : Chn R) :
    ev K ψ (capc K p (fun d => K.add (φ d) (K.neg (φ' d))) γ)
      = K.add (ev K ψ (capc K p φ γ)) (K.neg (ev K ψ (capc K p φ' γ))) := by
  rw [PDHom.cap_add K p φ (fun d => K.neg (φ' d)) ψ γ, PDHom.cap_neg K p φ' ψ γ]

/-- a cap product with a chain in V only sees ψ on V. -/
theorem loc_v (V : List Nat → Bool) (cV : Closed V) (p : Nat) (φ : List Nat → R) (c : R) (γ : Chn R)
    (hγ : SuppIn V γ) : Loc V (fun ψ => K.neg (K.mul c (ev K ψ (capc K p φ γ)))) := fun ψ ψ' h => by
  show K.neg (K.mul c (ev K ψ (capc K p φ γ))) = K.neg (K.mul c (ev K ψ' (capc K p φ γ)))
  rw [ev_supp K V ψ ψ' h _ (cap_supp K V cV p φ γ hγ)]

/-- **the square of the duality ladder at the difference map.** -/
theorem sq_dif (A B V : List Nat → Bool) (cA : Closed A) (cB : Closed B) (cI : Closed (inter A B)) (cV : Closed V)
    (hV : ∀ σ, V σ = true → inter A B σ = true) (p r : Nat) (γA γB γI : Chn R)
    (hSA : SuppIn A γA) (hSB : SuppIn B γB) (hSI : SuppIn (inter A B) γI)
    (hbA : SuppIn (inter A B) (bdc K (p + 1 + (r + 1 + 1)) γA)) (hbB : SuppIn (inter A B) (bdc K (p + 1 + (r + 1 + 1)) γB))
    (hbI : SuppIn V (bdc K (p + 1 + (r + 1)) γI)) (hbU : SuppIn V (bdc K (p + 1 + (r + 1 + 1)) (γA ++ γB)))
    (hI : ∀ φ ψ : List Nat → R, ev K ψ (capc K (p + 1) φ γI)
      = K.mul (sg K (p + 1)) (ev K ψ (capc K (p + 1) φ (bdc K (p + 1 + (r + 1 + 1)) γA)))) :
    Comm (MVRow.dif K A B (p + 1))
      (homProd (capR K A (inter A B) cA cI p (r + 1) γA hSA hbA) (capR K B (inter A B) cB cI p (r + 1) γB hSB hbB))
      (capR K (inter A B) V cI cV p r γI hSI hbI) (bdyS K A B V cA cB (r + 1)) := fun x hx => by
  have hD : (rel K (inter A B) V (r + 1)).Bd (fun ψ => K.neg (K.mul (sg K (p + 1))
      (ev K ψ (capc K (p + 1) (fun σ => x (Sum.inr σ)) (bdc K (p + 1 + (r + 1 + 1)) (γA ++ γB)))))) := by
    have lV := loc_v K V cV (p + 1) (fun σ => x (Sum.inr σ)) (sg K (p + 1)) _ hbU
    exact local_bd K (inter A B) V (r + 1) _ (lin_neg K _ (lin_smul K _ _ (lin_ev K _)))
      (loc_mono (inter A B) V hV _ lV) lV
  refine (rel K (inter A B) V (r + 1)).bext _ _ (fun ψ => ?_) hD
  show K.neg (K.mul (sg K (p + 1))
      (ev K ψ (capc K (p + 1) (fun σ => x (Sum.inr σ)) (bdc K (p + 1 + (r + 1 + 1)) (γA ++ γB)))))
    = K.add (ev K ψ (capc K (p + 1) (fun σ => K.add (x (Sum.inl σ)) (K.neg (x (Sum.inr σ)))) γI))
      (K.neg (K.add (ev K (cob K (r + 1 + 1) ψ) (capc K (p + 1) (fun σ => x (Sum.inl σ)) γA))
        (ev K (cob K (r + 1 + 1) ψ) (capc K (p + 1) (fun σ => x (Sum.inr σ)) γB))))
  rw [ev_cap_sub K (p + 1) (fun σ => x (Sum.inl σ)) (fun σ => x (Sum.inr σ)) ψ γI,
    hI (fun σ => x (Sum.inl σ)) ψ, hI (fun σ => x (Sum.inr σ)) ψ,
    cob_cap K A cA p (r + 1) γA hSA (fun σ => x (Sum.inl σ)) hx.1 ψ,
    cob_cap K B cB p (r + 1) γB hSB (fun σ => x (Sum.inr σ)) hx.2 ψ,
    ev_cap_bd_app K (p + 1) (p + 1 + (r + 1 + 1)) (fun σ => x (Sum.inr σ)) ψ γA γB]
  lib_ring

end

end PDLadderD

#print axioms PDLadderD.ev_cap_bd_app
#print axioms PDLadderD.ev_cap_sub
#print axioms PDLadderD.loc_v
#print axioms PDLadderD.sq_dif
