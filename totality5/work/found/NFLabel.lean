/-
  T106 (b), slice N4d(xiii). found/NFLabel — in the classical point:
  * for the concrete parameter value (found/NFParamsO), the product of two
    types smaller than μ is smaller than μ (both lie in one Beth stage, and
    a stage squared embeds in itself by Hessenberg);
  * orbit labels assembled from a level, a type τ and an index n: if equal
    level, type and index mean the same S-fixing orbit, and the types and
    indices range over types smaller than μ, then there are fewer than μ
    orbit labels (found/NFCountStep's OrbitSmall).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.NFCountStep

namespace Found

namespace NFLb

open CP WO Card NFP NFPO NFB NFS NFL NFA NFT NFU NFO NFCS BethS W1 CU

variable (K : Classical')

theorem single_inj {X : Type} : Inj (fun x : X => (fun z : X => z = x)) := fun a _ e => cast (congrFun e a) rfl

/-- earlier stages embed in later ones -/
theorem stage_mono (α β : W1 K) (h : Lt K β α) : ∃ f : B K β → B K α, Inj f :=
  ⟨fun x => up K α β h (fun z => z = x), fun _ _ e => single_inj _ _ (up_inj K α β h _ _ e)⟩

theorem stage_common (α α' : W1 K) : ∃ γ, (∃ f : B K α → B K γ, Inj f) ∧ (∃ f : B K α' → B K γ, Inj f) :=
  (linW K α α').elim (fun h => ⟨α', stage_mono K α' α h, ⟨fun x => x, fun _ _ e => e⟩⟩)
    (fun h => h.elim (fun e => by subst e; exact ⟨α, ⟨fun x => x, fun _ _ e => e⟩, ⟨fun x => x, fun _ _ e => e⟩⟩)
      (fun h => ⟨α, ⟨fun x => x, fun _ _ e => e⟩, stage_mono K α α' h⟩))

theorem stage_sq (γ : W1 K) : ∃ F : B K γ × B K γ → B K γ, Inj F :=
  Hess.hessenberg K (e := fun k => low K γ (nat_pn k)) (fun _ _ e => nat_pn_inj _ _ (low_inj K γ _ _ e))

/-- products of types smaller than μ are smaller than μ (concrete parameters) -/
theorem prod_small (A C : Type) (hA : Smaller A (mu K)) (hC : Smaller C (mu K)) : Smaller (A × C) (mu K) :=
  match below_stage K A hA.2, below_stage K C hC.2 with
  | ⟨α, f, hf⟩, ⟨α', g, hg⟩ => match stage_common K α α' with
    | ⟨γ, ⟨i, hi⟩, ⟨j, hj⟩⟩ => match stage_sq K γ with
      | ⟨F, hF⟩ =>
        let emb : A × C → B K γ := fun p => F (i (f p.1), j (g p.2))
        have he : Inj emb := fun p q e => by
          have e' := hF _ _ e
          have e1 : i (f p.1) = i (f q.1) := congrArg Prod.fst e'
          have e2 : j (g p.2) = j (g q.2) := congrArg Prod.snd e'
          exact Prod.ext (hf _ _ (hi _ _ e1)) (hg _ _ (hj _ _ e2))
        ⟨⟨fun p => ⟨γ, emb p⟩, fun p q e => he _ _ (stage_inj K γ _ _ e)⟩,
         fun ⟨k, hk⟩ => (strong_stage K γ).2 ⟨fun m => (fun z => z = emb (k m)), fun m m' e =>
           hk _ _ (he _ _ (single_inj _ _ e))⟩⟩

include K in
/-- ℕ is smaller than μ -/
theorem nat_small : Smaller Nat (mu K) :=
  match w1_ne K with
  | ⟨γ, _⟩ =>
    ⟨⟨fun k => ⟨γ, low K γ (nat_pn k)⟩, fun _ _ e => nat_pn_inj _ _ (low_inj K γ _ _ (stage_inj K γ _ _ e))⟩,
     fun ⟨k, hk⟩ => (strong_stage K γ).2 ⟨fun m => (fun z => z = low K γ (nat_pn (k m))), fun _ _ e =>
       hk _ _ (nat_pn_inj _ _ (low_inj K γ _ _ (single_inj _ _ e)))⟩⟩

/-- orbit labels from level, type and index -/
theorem orbitSmall_of_labels {α : (params K).Λ} (L : ∀ β, (params K).ltΛ β α → Lower (params K) β)
    (S : Addr (P := params K) α → Prop) (Typ C : Type) (hT : Smaller Typ (mu K)) (hC : Smaller C (mu K))
    (τ : ∀ β (h : (params K).ltΛ β α), (L β h).T → Typ) (n : ∀ β (h : (params K).ltΛ β α), (L β h).T → C)
    (orb : ∀ β h t t', τ β h t = τ β h t' → n β h t = n β h t' → Orb L S β h t t') :
    OrbitSmall L S :=
  ⟨Nat × (Typ × C), prod_small K _ _ (nat_small K) (prod_small K _ _ hT hC),
   fun β h t => (β, (τ β h t, n β h t)),
   fun _ _ _ _ _ _ e => congrArg Prod.fst e,
   fun β h t t' e => orb β h t t' (congrArg (fun p => p.2.1) e) (congrArg (fun p => p.2.2) e)⟩

end NFLb

end Found

#print axioms Found.NFLb.stage_common
#print axioms Found.NFLb.prod_small
#print axioms Found.NFLb.orbitSmall_of_labels
#print axioms Found.NFLb.single_inj
#print axioms Found.NFLb.stage_mono
#print axioms Found.NFLb.stage_sq
#print axioms Found.NFLb.nat_small
