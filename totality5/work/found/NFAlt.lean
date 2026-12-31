/-
  T106 (b), slice N4c(iv). found/NFAlt — in the classical point, codes and
  alternative extensions of the tangled-type construction (con-nf):
  * near-litters as data, their litter N° (the unique litter they are near),
    and the action of base permutations: (π N)° = π̂ (N°);
  * typed near-litters: lower data at γ embeds near-litters as γ-tangles,
    equivariantly;
  * a code at α is (β < α, a set B of β-tangles); allowable permutations act
    on codes; the alternative γ-extension (γ ≠ β) is the union of the local
    cardinals of the litters fuzz b, b ∈ B:
        A_γ(β, B) = { typed N | N° = fuzz b for some b ∈ B };
  * equivariance: for allowable π, A_γ(π • c) = π • A_γ(c) (pointwise ↔),
    from the exact coherence of f-maps (found/NFLitter).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.NFLitter

namespace Found

namespace NFA

open CP WO Card NFP NFPO NFB NFS NFL

variable (K : Classical') {P : ParamsO}

/-- near-litters as data -/
abbrev NLit (P : ParamsO) : Type := {S : Atom P → Prop // NearLitter P S}

def nlAct (π : BPerm P) (N : NLit P) : NLit P := ⟨img P π.g N.val, π.near _ N.property⟩

/-- the litter a near-litter is near -/
def litterOf (N : NLit P) : P.μ := K.ch (fun i => NearTo P N.val i) N.property

theorem litterOf_spec (N : NLit P) : NearTo P N.val (litterOf K N) := K.ch_spec (fun i => NearTo P N.val i) N.property

theorem litterOf_act (π : BPerm P) (N : NLit P) : litterOf K (nlAct π N) = lmap K π (litterOf K N) :=
  near_unique K _ _ _ (litterOf_spec K _)
    (trans_small K P _ _ _ (img_small P π _ _ (litterOf_spec K N)) (lmap_spec K π _))

/-- typed near-litters at a lower level γ -/
structure Typed {γ : P.Λ} (Lg : Lower P γ) where
  typed : NLit P → Lg.T
  typed_act : ∀ ρ, Lg.Allow ρ → ∀ N, Lg.eqv (Lg.act ρ (typed N)) (typed (nlAct (ρ (.bot γ)) N))

theorem act_inv_l {β : P.Λ} (Lb : Lower P β) (ρ : StrPerm P β) (hρ : Lb.Allow ρ) (t : Lb.T) :
    Lb.eqv (Lb.act (SInv P ρ) (Lb.act ρ t)) t :=
  have hi := Lb.allow_inv _ hρ
  Lb.eqv_trans (Lb.eqv_symm (Lb.act_mul _ _ hρ hi t))
    (Lb.eqv_trans (Lb.act_ext _ (SOne P β) (Lb.allow_mul _ _ hρ hi) Lb.allow_one (smul_inv P ρ) t) (Lb.act_one t))

theorem act_inv_r {β : P.Λ} (Lb : Lower P β) (ρ : StrPerm P β) (hρ : Lb.Allow ρ) (t : Lb.T) :
    Lb.eqv (Lb.act ρ (Lb.act (SInv P ρ) t)) t :=
  have hi := Lb.allow_inv _ hρ
  Lb.eqv_trans (Lb.eqv_symm (Lb.act_mul _ _ hi hρ t))
    (Lb.eqv_trans (Lb.act_ext _ (SOne P β) (Lb.allow_mul _ _ hi hρ) Lb.allow_one (sinv_mul P ρ) t) (Lb.act_one t))

variable {α : P.Λ} (L : ∀ β, P.ltΛ β α → Lower P β)

/-- a set of tangles respecting their equivalence -/
def RespS {β : P.Λ} (Lb : Lower P β) (B : Lb.T → Prop) : Prop := ∀ t t', Lb.eqv t t' → B t → B t'

/-- a code: a lower level and a set of its tangles -/
structure Code where
  β : P.Λ
  hβ : P.ltΛ β α
  B : (L β hβ).T → Prop
  resp : RespS (L β hβ) B

/-- the action on sets of γ-tangles -/
def setAct (γ : P.Λ) (hγ : P.ltΛ γ α) (π : StrPerm P α) (S : (L γ hγ).T → Prop) : (L γ hγ).T → Prop :=
  fun u => S ((L γ hγ).act (SInv P (deriv P π hγ)) u)

theorem setAct_resp (γ : P.Λ) (hγ : P.ltΛ γ α) (π : StrPerm P α) (hπ : Allowable L π) (S : (L γ hγ).T → Prop)
    (hS : RespS (L γ hγ) S) : RespS (L γ hγ) (setAct L γ hγ π S) :=
  fun _ _ e h => hS _ _ ((L γ hγ).act_resp _ ((L γ hγ).allow_inv _ (hπ.1 γ hγ)) e) h

def codeAct (π : StrPerm P α) (hπ : Allowable L π) (c : Code L) : Code L :=
  ⟨c.β, c.hβ, setAct L c.β c.hβ π c.B, setAct_resp L c.β c.hβ π hπ c.B c.resp⟩

/-- the alternative γ-extension of a code -/
def alt (γ : P.Λ) (hγ : P.ltΛ γ α) (Ty : Typed (L γ hγ)) (c : Code L) : (L γ hγ).T → Prop :=
  fun u => ∃ N b, c.B b ∧ litterOf K N = (L c.β c.hβ).fuzz b ∧ (L γ hγ).eqv (Ty.typed N) u

theorem alt_resp (γ : P.Λ) (hγ : P.ltΛ γ α) (Ty : Typed (L γ hγ)) (c : Code L) :
    RespS (L γ hγ) (alt K L γ hγ Ty c) :=
  fun _ _ e ⟨N, b, hb, hl, hu⟩ => ⟨N, b, hb, hl, (L γ hγ).eqv_trans hu e⟩

/-- equivariance of alternative extensions -/
theorem alt_equivariant (γ : P.Λ) (hγ : P.ltΛ γ α) (Ty : Typed (L γ hγ)) (π : StrPerm P α)
    (hπ : Allowable L π) (c : Code L) (ne : c.β ≠ γ) (u : (L γ hγ).T) :
    alt K L γ hγ Ty (codeAct L π hπ c) u ↔ setAct L γ hγ π (alt K L γ hγ Ty c) u := by
  let Lb := L c.β c.hβ
  let Lg := L γ hγ
  have hg := hπ.1 γ hγ
  have hgi := Lg.allow_inv _ hg
  constructor
  · intro ⟨N, b, hb, hl, hu⟩
    refine ⟨nlAct (BPerm.inv P (atLit π hγ)) N, Lb.act (SInv P (deriv P π c.hβ)) b, hb, ?_, ?_⟩
    · rw [litterOf_act, hl]
      exact coherence_exact K L (SInv P π) (allowable_inv L π hπ) c.β c.hβ γ hγ ne b
    · exact Lg.eqv_trans (Lg.eqv_symm (Ty.typed_act _ hgi N)) (Lg.act_resp _ hgi hu)
  · intro ⟨N, b, hb, hl, hu⟩
    refine ⟨nlAct (atLit π hγ) N, Lb.act (deriv P π c.hβ) b, ?_, ?_, ?_⟩
    · exact c.resp _ _ (Lb.eqv_symm (act_inv_l Lb _ (hπ.1 c.β c.hβ) b)) hb
    · rw [litterOf_act, hl]
      exact coherence_exact K L π hπ c.β c.hβ γ hγ ne b
    · exact Lg.eqv_trans (Lg.eqv_symm (Ty.typed_act _ hg N))
        (Lg.eqv_trans (Lg.act_resp _ hg hu) (act_inv_r Lg _ hg u))

end NFA

end Found

#print axioms Found.NFA.litterOf_act
#print axioms Found.NFA.act_inv_l
#print axioms Found.NFA.act_inv_r
#print axioms Found.NFA.alt_resp
#print axioms Found.NFA.setAct_resp
#print axioms Found.NFA.alt_equivariant
#print axioms Found.NFA.litterOf_spec
