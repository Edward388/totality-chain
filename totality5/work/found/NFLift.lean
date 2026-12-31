/-
  T106 (b), slice N4c(vii). found/NFLift — in the classical point, the
  recursion step of the tangled-type construction modulo the f-map: given
  lower data at every β < α (found/NFStruct, with equality as an
  equivalence) and typed near-litters, the t-sets of level α
  (found/NFSupp) with
  * pointwise equivalence of extensions as their equality,
  * the allowable permutations of level α (found/NFStruct) acting on them
    (extended by the identity to the other structural permutations, decided
    in the classical point),
  * any f-map TSet α → μ respecting the equality,
  form lower data at level α: the next level of the recursion.  The f-map
  itself (an injection TSet α → μ, i.e. at most μ t-sets) is the remaining
  counting part of the construction.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.NFSupp

namespace Found

namespace NFLi

open CP WO Card NFP NFPO NFB NFS NFL NFA NFT NFU

def bcase {A : Sort _} : (b : Bool) → (b = true → A) → (b = false → A) → A
  | true, t, _ => t rfl
  | false, _, f => f rfl

theorem bcase_true {A : Sort _} : (b : Bool) → (t : b = true → A) → (f : b = false → A) → (h : b = true) →
    bcase b t f = t h
  | true, _, _, rfl => rfl

variable (K : Classical') {P : ParamsO} {α : P.Λ} (L : ∀ β, P.ltΛ β α → Lower P β)
  (Ty : ∀ γ (h : P.ltΛ γ α), Typed (L γ h))

/-- the action of a structural permutation: the allowable action, the identity otherwise -/
def lact (π : StrPerm P α) (X : TSet K L Ty) : TSet K L Ty :=
  bcase (dec K (Allowable L π)) (fun h => tact K L Ty π ((dec_spec K _).1 h) X) (fun _ => X)

theorem lact_eq (π : StrPerm P α) (hπ : Allowable L π) (X : TSet K L Ty) :
    lact K L Ty π X = tact K L Ty π hπ X :=
  bcase_true _ _ _ ((dec_spec K _).2 hπ)

/-- g agrees where f agrees (for base permutations) -/
theorem g_of_f (π ρ : BPerm P) (h : ∀ a, π.f a = ρ.f a) (a : Atom P) : π.g a = ρ.g a := by
  have e1 := h (ρ.g a)
  rw [ρ.fg] at e1
  have e2 := congrArg π.g e1
  rw [π.gf] at e2
  exact e2.symm

/-- allowability depends only on the base permutations along non-bottom paths -/
theorem allowable_off (σ σ' : StrPerm P α)
    (off : ∀ δ (h : P.ltΛ δ α) A a, (σ (.cons δ h A)).f a = (σ' (.cons δ h A)).f a)
    (hσ : Allowable L σ) : Allowable L σ' :=
  ⟨fun β h => (L β h).allow_ext (deriv P σ h) (deriv P σ' h) (fun A a => off β h A a) (hσ.1 β h),
   fun β hβ γ hγ ne t => by
    have e1 : (L β hβ).fuzz ((L β hβ).act (deriv P σ hβ) t) = (L β hβ).fuzz ((L β hβ).act (deriv P σ' hβ) t) :=
      (L β hβ).fuzz_resp ((L β hβ).act_ext _ _ (hσ.1 β hβ)
        ((L β hβ).allow_ext (deriv P σ hβ) (deriv P σ' hβ) (fun A a => off β hβ A a) (hσ.1 β hβ))
        (fun A a => off β hβ A a) t)
    have h0 := hσ.2 β hβ γ hγ ne t
    rw [e1] at h0
    exact congr_small P _ _ _ (fun a => by
      show litter P _ ((σ (.cons γ hγ (.bot γ))).g a) ↔ litter P _ ((σ' (.cons γ hγ (.bot γ))).g a)
      rw [g_of_f _ _ (fun b => off γ hγ (.bot γ) b) a]) h0⟩

/-- the next level: t-sets of level α as lower data -/
def lift (fz : TSet K L Ty → P.μ) (fz_resp : ∀ X Y : TSet K L Ty, PEq K L Ty X.val Y.val → fz X = fz Y) :
    Lower P α where
  T := TSet K L Ty
  eqv X Y := PEq K L Ty X.val Y.val
  eqv_refl _ := fun _ _ _ => Iff.rfl
  eqv_symm e := peq_symm K L Ty e
  eqv_trans e e' := peq_trans K L Ty e e'
  act := lact K L Ty
  Allow := Allowable L
  allow_one := allowable_one K L
  allow_mul := allowable_mul K L
  allow_inv := allowable_inv L
  allow_ext π ρ e hπ := allowable_off L π ρ (fun δ h A a => e (.cons δ h A) a) hπ
  act_resp π hπ {X Y} e := by
    rw [lact_eq K L Ty π hπ, lact_eq K L Ty π hπ]
    exact NFT.act_resp K L Ty π hπ _ _ e
  act_ext π ρ hπ hρ e X := by
    rw [lact_eq K L Ty π hπ, lact_eq K L Ty ρ hρ]
    exact act_congr K L Ty π ρ hπ hρ e X.val
  act_one X := by
    rw [lact_eq K L Ty _ (allowable_one K L)]
    exact NFT.act_one K L Ty X.val
  act_mul π ρ hπ hρ X := by
    rw [lact_eq K L Ty _ (allowable_mul K L π ρ hπ hρ), lact_eq K L Ty π hπ, lact_eq K L Ty ρ hρ]
    exact NFT.act_mul K L Ty π ρ hπ hρ X.val
  fuzz := fz
  fuzz_resp {X Y} e := fz_resp X Y e

end NFLi

end Found

#print axioms Found.NFLi.bcase_true
#print axioms Found.NFLi.lact_eq
#print axioms Found.NFLi.allowable_off
#print axioms Found.NFLi.lift
#print axioms Found.NFLi.g_of_f
