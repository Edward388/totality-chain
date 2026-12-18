/-
  lang/PDLadderR — SC_MAP step S4d (Poincaré duality by Mayer–Vietoris induction): the square of the duality
  ladder at the restriction map. The cochain row restricts Φ on A ∪ B to (Φ, Φ) (lang/MVRow.res); the dual row
  splits a relative chain of (A ∪ B, V) into its parts on and off A (lang/PDSplit.quoS). With the vertical maps
  the cap products with γ_A on A, γ_B on B and γ_A + γ_B on A ∪ B (lang/PDCapRel.capR), the square commutes up to
  boundaries of (A, A ∩ B) and (B, A ∩ B): for chains c_A in A and c_B in B,
      ⟨ψ, c_A⟩ − ⟨ψ|_A, c_A + c_B⟩ = −⟨ψ|_A, c_B⟩,    ⟨ψ, c_B⟩ − ⟨ψ|_(off A), c_A + c_B⟩ = ⟨ψ|_A, c_B⟩
  and ψ ↦ ⟨ψ|_A, c_B⟩ only sees ψ on A ∩ B (loc_inter_on), so both differences are boundaries (comp_on, comp_off;
  lang/PDSplit.local_bd); the square is sq_res.
    ev_glue_on, ev_glue_zero, ev_split, loc_inter_on, lin_on_ev, comp_on, comp_off, sq_res
  Lean 4 core plus lang/PDCapRel, lang/PDSplit; proofs by hand (lib_ring), no axioms.
-/
import lang.PDCapRel
import lang.PDSplit
import lib.RingTac

namespace PDLadderR

open DetChain LibRing LibSum SimpCup SimpCob MVGlue MVExact LibSimpCap MVCap FiveLemF PDLoc PDRel PDSplit PDCapRel

section
variable {R : Type} (K : CRing R)

/-- on a chain in A the glued cochain is its A part. -/
theorem ev_glue_on (A : List Nat → Bool) (ψ χ : List Nat → R) (c : Chn R) (hc : SuppIn A c) :
    ev K (glue A ψ χ) c = ev K ψ c :=
  ev_supp K A (glue A ψ χ) ψ (fun σ hσ => by
    show cond (A σ) (ψ σ) (χ σ) = ψ σ
    rw [hσ]
    rfl) c hc

theorem ev_glue_zero (A : List Nat → Bool) (ψ : List Nat → R) (c : Chn R) (hc : SuppIn A c) :
    ev K (glue A (fun _ => K.zero) ψ) c = K.zero :=
  (ev_glue_on K A (fun _ => K.zero) ψ c hc).trans (LibCapCohom.ev_zero_of K (fun _ => K.zero) (fun _ => rfl) c)

/-- ⟨ψ, c⟩ = ⟨ψ on A, c⟩ + ⟨ψ off A, c⟩. -/
theorem ev_split (A : List Nat → Bool) (ψ : List Nat → R) (c : Chn R) :
    ev K ψ c = K.add (ev K (glue A ψ (fun _ => K.zero)) c) (ev K (glue A (fun _ => K.zero) ψ) c) := by
  rw [← ev_add]
  exact ev_ext K (fun σ => by
    show ψ σ = K.add (cond (A σ) (ψ σ) K.zero) (cond (A σ) K.zero (ψ σ))
    cases A σ with
    | true =>
      show ψ σ = K.add (ψ σ) K.zero
      lib_ring
    | false =>
      show ψ σ = K.add K.zero (ψ σ)
      lib_ring) c

/-- **ψ ↦ ⟨ψ on A, c_B⟩ only sees ψ on A ∩ B.** -/
theorem loc_inter_on (A B : List Nat → Bool) (cB : Chn R) (hB : SuppIn B cB) :
    Loc (inter A B) (fun ψ => ev K (glue A ψ (fun _ => K.zero)) cB) := fun ψ ψ' h =>
  ev_supp K B _ _ (fun σ hσ => by
    show cond (A σ) (ψ σ) K.zero = cond (A σ) (ψ' σ) K.zero
    cases hA : A σ with
    | false => rfl
    | true =>
      show ψ σ = ψ' σ
      exact h σ (by
        show (A σ && B σ) = true
        rw [hA, hσ]
        rfl)) cB hB

theorem lin_on_ev (A : List Nat → Bool) (cB : Chn R) :
    Lin K (fun ψ => ev K (glue A ψ (fun _ => K.zero)) cB) :=
  ⟨fun a b => by
    show ev K (glue A (fun σ => K.add (a σ) (b σ)) (fun _ => K.zero)) cB
      = K.add (ev K (glue A a (fun _ => K.zero)) cB) (ev K (glue A b (fun _ => K.zero)) cB)
    rw [← ev_add]
    exact ev_ext K (fun σ => by
      show cond (A σ) (K.add (a σ) (b σ)) K.zero = K.add (cond (A σ) (a σ) K.zero) (cond (A σ) (b σ) K.zero)
      cases A σ with
      | true => rfl
      | false =>
        show K.zero = K.add K.zero K.zero
        lib_ring) cB,
   fun x a => by
    show ev K (glue A (fun σ => K.mul x (a σ)) (fun _ => K.zero)) cB = K.mul x (ev K (glue A a (fun _ => K.zero)) cB)
    rw [← ev_mul]
    exact ev_ext K (fun σ => by
      show cond (A σ) (K.mul x (a σ)) K.zero = K.mul x (cond (A σ) (a σ) K.zero)
      cases A σ with
      | true => rfl
      | false =>
        show K.zero = K.mul x K.zero
        lib_ring) cB⟩

/-- **the A component of the square is a boundary of (A, A ∩ B).** -/
theorem comp_on (A B : List Nat → Bool) (cA cB : Chn R) (hA : SuppIn A cA) (hB : SuppIn B cB) (r : Nat) :
    (rel K A (inter A B) r).Bd (fun ψ => K.add (ev K ψ cA) (K.neg (onA K A (fun χ => ev K χ (cA ++ cB)) ψ))) := by
  have e : ∀ ψ, K.neg (ev K (glue A ψ (fun _ => K.zero)) cB)
      = K.add (ev K ψ cA) (K.neg (onA K A (fun χ => ev K χ (cA ++ cB)) ψ)) := fun ψ => by
    show K.neg (ev K (glue A ψ (fun _ => K.zero)) cB)
      = K.add (ev K ψ cA) (K.neg (ev K (glue A ψ (fun _ => K.zero)) (cA ++ cB)))
    rw [ev_app, ev_glue_on K A ψ (fun _ => K.zero) cA hA]
    lib_ring
  have lo := loc_neg K (inter A B) _ (loc_inter_on K A B cB hB)
  exact local_bd K A (inter A B) r _ (lin_ext K _ _ e (lin_neg K _ (lin_on_ev K A cB)))
    (loc_mono A (inter A B) (fun σ h => and_l' _ _ h) _ (loc_ext (inter A B) _ _ e lo)) (loc_ext (inter A B) _ _ e lo)

/-- **the B component of the square is a boundary of (B, A ∩ B).** -/
theorem comp_off (A B : List Nat → Bool) (cA cB : Chn R) (hA : SuppIn A cA) (hB : SuppIn B cB) (r : Nat) :
    (rel K B (inter A B) r).Bd (fun ψ => K.add (ev K ψ cB) (K.neg (offA K A (fun χ => ev K χ (cA ++ cB)) ψ))) := by
  have e : ∀ ψ, ev K (glue A ψ (fun _ => K.zero)) cB
      = K.add (ev K ψ cB) (K.neg (offA K A (fun χ => ev K χ (cA ++ cB)) ψ)) := fun ψ => by
    show ev K (glue A ψ (fun _ => K.zero)) cB
      = K.add (ev K ψ cB) (K.neg (ev K (glue A (fun _ => K.zero) ψ) (cA ++ cB)))
    rw [ev_app, ev_glue_zero K A ψ cA hA, ev_split K A ψ cB]
    lib_ring
  have lo := loc_inter_on K A B cB hB
  exact local_bd K B (inter A B) r _ (lin_ext K _ _ e (lin_on_ev K A cB))
    (loc_mono B (inter A B) (fun σ h => and_r' _ _ h) _ (loc_ext (inter A B) _ _ e lo)) (loc_ext (inter A B) _ _ e lo)

/-- **the square of the duality ladder at the restriction map.** -/
theorem sq_res (A B V : List Nat → Bool) (cA' : Closed A) (cB' : Closed B) (cU : Closed (union A B)) (cV : Closed V)
    (cI : Closed (inter A B)) (hV : ∀ σ, V σ = true → inter A B σ = true) (p r : Nat) (γA γB : Chn R)
    (hSA : SuppIn A γA) (hSB : SuppIn B γB) (hSU : SuppIn (union A B) (γA ++ γB))
    (hbA : SuppIn (inter A B) (bdc K (p + 1 + (r + 1)) γA)) (hbB : SuppIn (inter A B) (bdc K (p + 1 + (r + 1)) γB))
    (hbU : SuppIn V (bdc K (p + 1 + (r + 1)) (γA ++ γB))) :
    Comm (MVRow.res K A B (p + 1)) (capR K (union A B) V cU cV p r (γA ++ γB) hSU hbU)
      (homProd (capR K A (inter A B) cA' cI p r γA hSA hbA) (capR K B (inter A B) cB' cI p r γB hSB hbB))
      (quoS K A B V cA' cB' hV (r + 1)) := fun Φ _ =>
  ⟨(rel K A (inter A B) (r + 1)).bext _ _ (fun ψ => by
      show _ = K.add (ev K ψ (capc K (p + 1) Φ γA))
        (K.neg (onA K A (fun χ => ev K χ (capc K (p + 1) Φ (γA ++ γB))) ψ))
      rw [capc_app])
    (comp_on K A B _ _ (cap_supp K A cA' (p + 1) Φ γA hSA) (cap_supp K B cB' (p + 1) Φ γB hSB) (r + 1)),
   (rel K B (inter A B) (r + 1)).bext _ _ (fun ψ => by
      show _ = K.add (ev K ψ (capc K (p + 1) Φ γB))
        (K.neg (offA K A (fun χ => ev K χ (capc K (p + 1) Φ (γA ++ γB))) ψ))
      rw [capc_app])
    (comp_off K A B _ _ (cap_supp K A cA' (p + 1) Φ γA hSA) (cap_supp K B cB' (p + 1) Φ γB hSB) (r + 1))⟩

end

end PDLadderR

#print axioms PDLadderR.ev_glue_on
#print axioms PDLadderR.ev_glue_zero
#print axioms PDLadderR.ev_split
#print axioms PDLadderR.loc_inter_on
#print axioms PDLadderR.lin_on_ev
#print axioms PDLadderR.comp_on
#print axioms PDLadderR.comp_off
#print axioms PDLadderR.sq_res
