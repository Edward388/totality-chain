/-
  lang/PDLadderC — SC_MAP step S4d (Poincaré duality by Mayer–Vietoris induction): the square of the duality
  ladder at the connecting map. The cochain row sends a cocycle χ on A ∩ B to conn χ = δ(χ extended by 0) on A and
  0 off A (lang/MVRow.cnt); the dual row includes H(A ∩ B, V) into H(A ∪ B, V) (lang/PDRel.inc). The vertical maps
  are the cap products with γ_A + γ_B on A ∪ B and with γ_I on A ∩ B, γ_I pairing as sg · ∂γ_A (as in
  lang/PDLadderD). On γ_B the connecting cochain vanishes (on A ∩ B it is δχ = 0), on γ_A it is δE, E = χ extended
  by 0, and the Leibniz rule (lang/PDCapRel.bd_split) gives
      ⟨ψ, (γ_A + γ_B) ∩ conn χ⟩ = ⟨ψ, ∂γ_A ∩ χ⟩ − sg ⟨δψ, γ_A ∩ E⟩,
  so with sg² = 1 the square commutes up to the sign sg and a relative boundary ψ ↦ G(δψ) (sq_cnt).
    conn_b, ev_conn, sq_cnt
  Lean 4 core plus lang/PDLadderD; proofs by hand (lib_ring), no axioms.
-/
import lang.PDLadderD
import lib.RingTac

namespace PDLadderC

open DetChain LibRing LibSum SimpCup SimpCob MVGlue MVExact LibSimpCap MVCap FiveLemF PDLoc PDRel PDSplit PDCapRel

section
variable {R : Type} (K : CRing R)

/-- the connecting cochain of a cocycle on A ∩ B vanishes on B. -/
theorem conn_b (A B : List Nat → Bool) (cI : Closed (inter A B)) (n : Nat) (χ : List Nat → R)
    (hχ : CocOn K (inter A B) (n + 1) χ) (σ : List Nat) (hσ : B σ = true) :
    MVConn.conn K A B (n + 1) χ σ = K.zero := by
  show cond (A σ) (cob K (n + 1) (ext0 K (inter A B) χ) σ) K.zero = K.zero
  cases hA : A σ with
  | false => rfl
  | true =>
    have hI : inter A B σ = true := by
      show (A σ && B σ) = true
      rw [hA, hσ]
      rfl
    show cob K (n + 1) (ext0 K (inter A B) χ) σ = K.zero
    rw [cob_ext0 K (inter A B) cI (n + 1) χ σ hI]
    exact hχ σ hI

/-- **the cap product with γ_A + γ_B of the connecting cochain.** -/
theorem ev_conn (A B : List Nat → Bool) (cA : Closed A) (cB : Closed B) (cI : Closed (inter A B)) (p r : Nat)
    (γA γB : Chn R) (hSA : SuppIn A γA) (hSB : SuppIn B γB)
    (hbA : SuppIn (inter A B) (bdc K (p + 1 + 1 + (r + 1)) γA)) (χ : List Nat → R)
    (hχ : CocOn K (inter A B) (p + 1 + 1) χ) (ψ : List Nat → R) :
    ev K ψ (capc K (p + 1 + 1) (MVConn.conn K A B (p + 1 + 1) χ) (γA ++ γB))
      = K.add (ev K ψ (capc K (p + 1) χ (bdc K (p + 1 + 1 + (r + 1)) γA)))
        (K.neg (K.mul (sg K (p + 1)) (ev K (cob K (r + 1 + 1) ψ) (capc K (p + 1) (ext0 K (inter A B) χ) γA)))) := by
  rw [capc_app, ev_app,
    cap_restr K A cA (p + 1 + 1) (MVConn.conn K A B (p + 1 + 1) χ) (cob K (p + 1 + 1) (ext0 K (inter A B) χ))
      (fun σ h => glue_left A _ _ σ h) γA hSA,
    cap_restr K B cB (p + 1 + 1) (MVConn.conn K A B (p + 1 + 1) χ) (fun _ => K.zero)
      (fun σ h => conn_b K A B cI (p + 1) χ hχ σ h) γB hSB,
    PDHom.ev_cap_zero K _ ψ γB,
    ← cap_restr K (inter A B) cI (p + 1) (ext0 K (inter A B) χ) χ (fun σ h => ext0_on K (inter A B) χ σ h) _ hbA]
  have h := bd_split K A cA (p + 1) r γA hSA (cob K (p + 1 + 1) (ext0 K (inter A B) χ)) (ext0 K (inter A B) χ)
    (fun _ _ => rfl) ψ
  rw [← h]
  lib_ring

/-- **the square of the duality ladder at the connecting map** (up to the sign sg). -/
theorem sq_cnt (A B V : List Nat → Bool) (cA : Closed A) (cB : Closed B) (cI : Closed (inter A B))
    (cU : Closed (union A B)) (cV : Closed V) (p r : Nat) (γA γB γI : Chn R)
    (hSA : SuppIn A γA) (hSB : SuppIn B γB) (hSI : SuppIn (inter A B) γI) (hSU : SuppIn (union A B) (γA ++ γB))
    (hbA : SuppIn (inter A B) (bdc K (p + 1 + 1 + (r + 1)) γA)) (hbI : SuppIn V (bdc K (p + 1 + (r + 1)) γI))
    (hbU : SuppIn V (bdc K (p + 1 + 1 + (r + 1)) (γA ++ γB)))
    (hI : ∀ φ ψ : List Nat → R, ev K ψ (capc K (p + 1) φ γI)
      = K.mul (sg K (p + 1)) (ev K ψ (capc K (p + 1) φ (bdc K (p + 1 + 1 + (r + 1)) γA))))
    (χ : List Nat → R) (hχ : (MVRow.coc K (inter A B) (p + 1)).Z χ) :
    Eqv (rel K (union A B) V (r + 1))
      ((capR K (union A B) V cU cV (p + 1) r (γA ++ γB) hSU hbU).f ((MVRow.cnt K A B cA cB (p + 1)).f χ))
      (fun ψ => K.mul (sg K (p + 1))
        ((inc K (union A B) (inter A B) V (c_u A B) (r + 1)).f ((capR K (inter A B) V cI cV p r γI hSI hbI).f χ) ψ)) := by
  have lG := loc_g K A cA (p + 1) γA hSA (ext0 K (inter A B) χ)
  have nG := lin_g K (p + 1) γA (ext0 K (inter A B) χ)
  have hD : (rel K (union A B) V (r + 1)).Bd (fun ψ => K.neg (K.mul (sg K (p + 1))
      (ev K (cob K (r + 1 + 1) ψ) (capc K (p + 1) (ext0 K (inter A B) χ) γA)))) :=
    ⟨⟨lin_cob K A _ nG lG (r + 1 + 1),
      loc_mono (union A B) A (fun _ h => MVKer.or_l _ _ h) _ (PDSplit.loc_cob K A cA _ lG (r + 1 + 1))⟩,
     fun χ' => K.neg (K.mul (sg K (p + 1)) (ev K χ' (capc K (p + 1) (ext0 K (inter A B) χ) γA))),
     ⟨nG, loc_mono (union A B) A (fun _ h => MVKer.or_l _ _ h) _ lG⟩,
     loc_ext V (fun _ => K.zero) _ (fun ψ => by
        show K.zero = K.add (K.neg (K.mul (sg K (p + 1)) (ev K (cob K (r + 1 + 1) ψ) (capc K (p + 1) (ext0 K (inter A B) χ) γA))))
          (K.neg (K.neg (K.mul (sg K (p + 1)) (ev K (cob K (r + 1 + 1) ψ) (capc K (p + 1) (ext0 K (inter A B) χ) γA)))))
        lib_ring) (fun _ _ _ => rfl)⟩
  refine (rel K (union A B) V (r + 1)).bext _ _ (fun ψ => ?_) hD
  show K.neg (K.mul (sg K (p + 1)) (ev K (cob K (r + 1 + 1) ψ) (capc K (p + 1) (ext0 K (inter A B) χ) γA)))
    = K.add (ev K ψ (capc K (p + 1 + 1) (MVConn.conn K A B (p + 1 + 1) χ) (γA ++ γB)))
      (K.neg (K.mul (sg K (p + 1)) (ev K ψ (capc K (p + 1) χ γI))))
  rw [ev_conn K A B cA cB cI p r γA γB hSA hSB hbA χ hχ ψ, hI χ ψ]
  have hs := LibCapCohom.sg_sq K (p + 1)
  generalize sg K (p + 1) = s at hs ⊢
  generalize ev K ψ (capc K (p + 1) χ (bdc K (p + 1 + 1 + (r + 1)) γA)) = c
  generalize ev K (cob K (r + 1 + 1) ψ) (capc K (p + 1) (ext0 K (inter A B) χ) γA) = b
  have e : K.mul s (K.mul s c) = K.mul (K.mul s s) c := by lib_ring
  rw [e, hs]
  lib_ring

end

end PDLadderC

#print axioms PDLadderC.conn_b
#print axioms PDLadderC.ev_conn
#print axioms PDLadderC.sq_cnt
