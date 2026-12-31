/-
  T106 (b), slice N4c(vi). found/NFSupp — in the classical point, supports
  of pre-t-sets (con-nf's symmetry condition):
  * a support of a pre-t-set X is a small set S of addresses (path, atom)
    such that every allowable permutation fixing S pointwise fixes X (up to
    pointwise equivalence of extensions);
  * supports are transported: if S supports X then π S supports π • X, for
    every allowable π (conjugation π⁻¹ ρ π stays allowable);
  * the t-sets of level α (supported pre-t-sets) are closed under the action.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.NFTSet

namespace Found

namespace NFU

open CP WO Card NFP NFPO NFB NFS NFL NFA NFT

variable (K : Classical') {P : ParamsO} {α : P.Λ} (L : ∀ β, P.ltΛ β α → Lower P β)
  (Ty : ∀ γ (h : P.ltΛ γ α), Typed (L γ h))

/-- S supports X -/
def SuppT (X : Pre K L Ty) (S : Addr (P := P) α → Prop) : Prop :=
  Small P {s // S s} ∧ ∀ ρ (hρ : Allowable L ρ), (∀ s, S s → actA ρ s = s) → PEq K L Ty (act K L Ty ρ hρ X) X

theorem peq_symm {X Y : Pre K L Ty} (e : PEq K L Ty X Y) : PEq K L Ty Y X := fun γ h u => (e γ h u).symm
theorem peq_trans {X Y Z : Pre K L Ty} (e : PEq K L Ty X Y) (e' : PEq K L Ty Y Z) : PEq K L Ty X Z :=
  fun γ h u => (e γ h u).trans (e' γ h u)

/-- the action depends only on the permutation pointwise -/
theorem act_congr (π ρ : StrPerm P α) (hπ : Allowable L π) (hρ : Allowable L ρ) (e : SEq P π ρ) (X : Pre K L Ty) :
    PEq K L Ty (act K L Ty π hπ X) (act K L Ty ρ hρ X) := fun γ h u =>
  E_iff K L Ty X γ h ((L γ h).act_ext (SInv P (deriv P π h)) (SInv P (deriv P ρ h)) ((L γ h).allow_inv _ (hπ.1 γ h))
    ((L γ h).allow_inv _ (hρ.1 γ h)) (fun A a => by
    show (π (.cons γ h A)).g a = (ρ (.cons γ h A)).g a
    have e1 := e (.cons γ h A) ((ρ (.cons γ h A)).g a)
    rw [(ρ (.cons γ h A)).fg] at e1
    have e2 := congrArg (π (.cons γ h A)).g e1
    rw [(π (.cons γ h A)).gf] at e2
    exact e2.symm) u)

/-- supports are transported by the action -/
theorem supp_act (X : Pre K L Ty) (S : Addr (P := P) α → Prop) (h : SuppT K L Ty X S)
    (π : StrPerm P α) (hπ : Allowable L π) : SuppT K L Ty (act K L Ty π hπ X) (imgA π S) := by
  refine ⟨small_of_inj P (fun s => ⟨actA (SInv P π) s.val, s.property⟩) (fun s t e => Subtype.ext (by
    have e' : actA (SInv P π) s.val = actA (SInv P π) t.val := congrArg Subtype.val e
    have := congrArg (actA π) e'
    rw [actA_inv', actA_inv'] at this
    exact this)) h.1, fun ρ hρ hfix => ?_⟩
  let σ := SMul P (SMul P π ρ) (SInv P π)
  have hσ : Allowable L σ := allowable_mul K L _ _ (allowable_mul K L _ _ hπ hρ) (allowable_inv L π hπ)
  have fix : ∀ s, S s → actA σ s = s := fun s hs => by
    have hs' : imgA π S (actA π s) := by
      show S (actA (SInv P π) (actA π s))
      rw [actA_inv]
      exact hs
    show actA (SInv P π) (actA ρ (actA π s)) = s
    rw [hfix _ hs', actA_inv]
  have h1 := h.2 σ hσ fix
  -- act ρ (act π X) ≈ act (π ρ) X ≈ act (σ π) X ≈ act π (act σ X) ≈ act π X
  have e : SEq P (SMul P σ π) (SMul P π ρ) := fun A a => by
    show (π A).f ((π A).g ((ρ A).f ((π A).f a))) = (ρ A).f ((π A).f a)
    rw [(π A).fg]
  exact peq_trans K L Ty (peq_symm K L Ty (NFT.act_mul K L Ty π ρ hπ hρ X))
    (peq_trans K L Ty (act_congr K L Ty _ _ _ (allowable_mul K L _ _ hσ hπ) (fun A a => (e A a).symm) X)
      (peq_trans K L Ty (NFT.act_mul K L Ty σ π hσ hπ X) (act_resp K L Ty π hπ _ _ h1)))

/-- t-sets of level α: supported pre-t-sets -/
def TSet : Type := {X : Pre K L Ty // ∃ S, SuppT K L Ty X S}

def tact (π : StrPerm P α) (hπ : Allowable L π) (X : TSet K L Ty) : TSet K L Ty :=
  ⟨act K L Ty π hπ X.val, match X.property with
    | ⟨S, hS⟩ => ⟨imgA π S, supp_act K L Ty X.val S hS π hπ⟩⟩

end NFU

end Found

#print axioms Found.NFU.act_congr
#print axioms Found.NFU.supp_act
#print axioms Found.NFU.tact
#print axioms Found.NFU.peq_symm
#print axioms Found.NFU.peq_trans
