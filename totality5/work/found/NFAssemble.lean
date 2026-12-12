/-
  T106 (b), slice N4d(vii). found/NFAssemble — in the classical point,
  freedom of action one level up (con-nf): if the lower levels' allowable
  permutations and actions do not depend on the base permutation at their
  own bottom path, and the f-maps of different levels have disjoint images
  and are injective up to equality, then every family of lower allowable
  permutations (ρ_β)_{β<α} is the family of derivatives (off the bottom
  paths) of an allowable permutation of level α: the base permutation at
  each path γ → ⊥ is the one forced on inflexible litters
  (found/NFInflex), which gives the coherence of f-maps exactly.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.NFInflex
import found.NFAlt
import found.NFStruct

namespace Found

namespace NFAs

open CP WO Card NFP NFPO NFB NFS NFL NFI

variable (K : Classical') {P : ParamsO}

/-- two structural permutations agree off the bottom path -/
def OffBot {β : P.Λ} (σ σ' : StrPerm P β) : Prop := ∀ δ (h : P.ltΛ δ β) A a, (σ (.cons δ h A)).f a = (σ' (.cons δ h A)).f a

/-- lower data not looking at its own bottom path -/
structure BotIndep {β : P.Λ} (Lb : Lower P β) : Prop where
  allow : ∀ σ σ', OffBot σ σ' → Lb.Allow σ → Lb.Allow σ'
  act : ∀ σ σ', OffBot σ σ' → Lb.Allow σ → ∀ t, Lb.eqv (Lb.act σ t) (Lb.act σ' t)

variable {α : P.Λ} (L : ∀ β, P.ltΛ β α → Lower P β)

/-- the assembled structural permutation -/
def asm (base : ∀ γ, P.ltΛ γ α → BPerm P) (ρ : ∀ β (_ : P.ltΛ β α), StrPerm P β) : StrPerm P α
  | .bot _ => BPerm.one P
  | .cons γ h (.bot _) => base γ h
  | .cons γ h (.cons δ h' A) => ρ γ h (.cons δ h' A)

theorem asm_off (base : ∀ γ, P.ltΛ γ α → BPerm P) (ρ : ∀ β (_ : P.ltΛ β α), StrPerm P β)
    (β : P.Λ) (h : P.ltΛ β α) : OffBot (deriv P (asm base ρ) h) (ρ β h) := fun _ _ _ _ => rfl

include K in
/-- freedom of action at level α -/
theorem assemble (bi : ∀ β h, BotIndep (L β h))
    (fz_inj : ∀ β h t t', (L β h).fuzz t = (L β h).fuzz t' → (L β h).eqv t t')
    (fz_disj : ∀ β h β' h' t t', (L β h).fuzz t = (L β' h').fuzz t' → β = β')
    (ρ : ∀ β (_ : P.ltΛ β α), StrPerm P β) (hρ : ∀ β h, (L β h).Allow (ρ β h)) :
    ∃ π, Allowable L π ∧ ∀ β h, OffBot (deriv P π h) (ρ β h) := by
  let I := {β : P.Λ // P.ltΛ β α}
  let T : I → Type := fun i => (L i.1 i.2).T
  have ex := free_inflex K T (fun i => (L i.1 i.2).eqv) (fun i => (L i.1 i.2).fuzz)
    (fun i _ _ e => (L i.1 i.2).fuzz_resp e) (fun i => fz_inj i.1 i.2)
    (fun i j t t' e => Subtype.ext (fz_disj i.1 i.2 j.1 j.2 t t' e))
    (fun i => (L i.1 i.2).act (ρ i.1 i.2)) (fun i => (L i.1 i.2).act (SInv P (ρ i.1 i.2)))
    (fun i _ _ e => (L i.1 i.2).act_resp _ (hρ i.1 i.2) e)
    (fun i _ _ e => (L i.1 i.2).act_resp _ ((L i.1 i.2).allow_inv _ (hρ i.1 i.2)) e)
    (fun i t => NFA.act_inv_r (L i.1 i.2) _ (hρ i.1 i.2) t)
    (fun i t => NFA.act_inv_l (L i.1 i.2) _ (hρ i.1 i.2) t)
  match ex with
  | ⟨b, hb⟩ =>
    refine ⟨asm (fun _ _ => b) ρ, ⟨fun β h => (bi β h).allow (ρ β h) _ (fun _ _ _ _ => rfl) (hρ β h),
      fun β hβ γ hγ _ t => ?_⟩, asm_off (fun _ _ => b) ρ⟩
    have e1 : (L β hβ).fuzz ((L β hβ).act (deriv P (asm (fun _ _ => b) ρ) hβ) t) = (L β hβ).fuzz ((L β hβ).act (ρ β hβ) t) :=
      (L β hβ).fuzz_resp ((L β hβ).eqv_symm ((bi β hβ).act (ρ β hβ) (deriv P (asm (fun _ _ => b) ρ) hβ) (fun _ _ _ _ => rfl) (hρ β hβ) t))
    have e2 : lmap K b ((L β hβ).fuzz t) = (L β hβ).fuzz ((L β hβ).act (ρ β hβ) t) := hb ⟨β, hβ⟩ t
    show NearTo P (img P b.g (litter P ((L β hβ).fuzz t))) _
    rw [e1, ← e2]
    exact lmap_spec K b _

end NFAs

end Found

#print axioms Found.NFAs.asm_off
#print axioms Found.NFAs.assemble
