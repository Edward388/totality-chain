/-
  T106 (b), slice N4d(viii). found/NFLiftBI — the lifted level (found/NFLift)
  satisfies the hypothesis of freedom of action one level up
  (found/NFAssemble): its allowable permutations and its action on t-sets
  do not depend on the base permutation at its own bottom path.  So the
  free-action step can be iterated along the levels.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.NFAssemble
import found.NFLift

namespace Found

namespace NFLB

open CP WO Card NFP NFPO NFB NFS NFL NFA NFT NFU NFLi NFAs

variable (K : Classical') {P : ParamsO} {α : P.Λ} (L : ∀ β, P.ltΛ β α → Lower P β)
  (Ty : ∀ γ (h : P.ltΛ γ α), Typed (L γ h))

/-- the action on pre-t-sets only sees non-bottom paths -/
theorem act_off (σ σ' : StrPerm P α) (hσ : Allowable L σ) (hσ' : Allowable L σ') (off : OffBot σ σ')
    (X : Pre K L Ty) : PEq K L Ty (act K L Ty σ hσ X) (act K L Ty σ' hσ' X) := fun γ h u =>
  E_iff K L Ty X γ h ((L γ h).act_ext (SInv P (deriv P σ h)) (SInv P (deriv P σ' h)) ((L γ h).allow_inv _ (hσ.1 γ h))
    ((L γ h).allow_inv _ (hσ'.1 γ h)) (fun A a => by
      show (σ (.cons γ h A)).g a = (σ' (.cons γ h A)).g a
      exact g_of_f _ _ (fun b => off γ h A b) a) u)

theorem lact_off (σ σ' : StrPerm P α) (off : OffBot σ σ') (hσ : Allowable L σ) (X : TSet K L Ty) :
    PEq K L Ty (lact K L Ty σ X).val (lact K L Ty σ' X).val := by
  rw [lact_eq K L Ty σ hσ, lact_eq K L Ty σ' (allowable_off L σ σ' off hσ)]
  exact act_off K L Ty σ σ' hσ (allowable_off L σ σ' off hσ) off X.val

/-- the lifted level is bottom-independent -/
theorem lift_botIndep (fz : TSet K L Ty → P.μ) (fz_resp : ∀ X Y : TSet K L Ty, PEq K L Ty X.val Y.val → fz X = fz Y) :
    BotIndep (lift K L Ty fz fz_resp) where
  allow σ σ' off hσ := allowable_off L σ σ' off hσ
  act σ σ' off hσ X := lact_off K L Ty σ σ' off hσ X

end NFLB

end Found

#print axioms Found.NFLB.act_off
#print axioms Found.NFLB.lift_botIndep
#print axioms Found.NFLB.lact_off
