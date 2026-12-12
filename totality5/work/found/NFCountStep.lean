/-
  T106 (b), slice N4d(xii). found/NFCountStep — in the classical point, the
  counting step in cardinal form:
  * cardinal strong limit: every type smaller than μ has its power set
    smaller than μ (holds for the parameter value of found/NFParamsO via
    the Beth stages);
  * if the orbits of lower tangles under the S-fixing allowable
    permutations have fewer than μ labels (labels of different levels
    differ), then the t-sets supported by S inject into μ (up to equality,
    by a map respecting equality) through the power set of the labels,
    made extensional by canonical representatives: the per-support bound
    of found/NFReduce, hence the f-map;
  * the parameter value of found/NFParamsO satisfies the cardinal strong
    limit (every ν < μ lies in a Beth stage whose power set is < μ).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.NFOrbit
import found.NFParamsO

namespace Found

namespace NFCS

open CP WO Card NFP NFPO NFB NFS NFL NFA NFT NFU NFR NFO NFC

variable (K : Classical') {P : ParamsO} {α : P.Λ}
  (L : ∀ β, P.ltΛ β α → Lower P β) (Ty : ∀ γ (h : P.ltΛ γ α), Typed (L γ h))

/-- cardinal strong limit (extensional form): the power set of a type smaller than μ is coded into μ -/
def CardStrong (P : ParamsO) : Prop :=
  ∀ R : Type, Smaller R P.μ → ∃ c : (R → Prop) → P.μ, ∀ Q Q', c Q = c Q' → ∀ r, Q r ↔ Q' r

/-- fewer than μ orbit labels -/
def OrbitSmall (S : Addr (P := P) α → Prop) : Prop :=
  ∃ (R : Type), Smaller R P.μ ∧ ∃ r : ∀ β (h : P.ltΛ β α), (L β h).T → R,
    (∀ β h t β' h' t', r β h t = r β' h' t' → β = β') ∧ (∀ β h t t', r β h t = r β h t' → Orb L S β h t t')

/-- the labels of a pre-t-set: orbits meeting its extensions -/
def lab {R : Type} (r : ∀ β (h : P.ltΛ β α), (L β h).T → R) (X : Pre K L Ty) : R → Prop :=
  fun q => ∃ β h t, r β h t = q ∧ X.E β h t

theorem lab_determines {R : Type} (S : Addr (P := P) α → Prop) (r : ∀ β (h : P.ltΛ β α), (L β h).T → R)
    (disj : ∀ β h t β' h' t', r β h t = r β' h' t' → β = β')
    (refl : ∀ β h t t', r β h t = r β h t' → Orb L S β h t t')
    (X Y : Pre K L Ty) (hX : SuppT K L Ty X S) (hY : SuppT K L Ty Y S)
    (hl : ∀ q, lab K L Ty r X q ↔ lab K L Ty r Y q) : PEq K L Ty X Y := by
  intro β h t
  constructor
  · intro ht
    match (hl _).1 ⟨β, h, t, rfl, ht⟩ with
    | ⟨β', h', t', hq, ht'⟩ =>
      have eb := disj _ _ _ _ _ _ hq
      subst eb
      exact invariant K L Ty Y S hY _ _ t' t (refl _ _ _ _ hq) ht'
  · intro ht
    match (hl _).2 ⟨β, h, t, rfl, ht⟩ with
    | ⟨β', h', t', hq, ht'⟩ =>
      have eb := disj _ _ _ _ _ _ hq
      subst eb
      exact invariant K L Ty X S hX _ _ t' t (refl _ _ _ _ hq) ht'

include K in
/-- the counting step: small orbit counts give the per-support bound, hence the f-map -/
theorem bound_of_small (hc : CardStrong P) (hO : ∀ B : SSet P (Addr (P := P) α), OrbitSmall L B.S) :
    Bound K L Ty := fun B =>
  match hO B with
  | ⟨R, hR, r, disj, refl⟩ => match hc R hR with
    | ⟨c, hcc⟩ =>
      ⟨fun X => c (can K (lab K L Ty r X.val)),
       fun _ _ e => congrArg c (can_ext K _ _ (fun _ =>
         ⟨fun ⟨β, h, t, hq, ht⟩ => ⟨β, h, t, hq, (e β h t).1 ht⟩,
          fun ⟨β, h, t, hq, ht⟩ => ⟨β, h, t, hq, (e β h t).2 ht⟩⟩)),
       fun X Y eq => lab_determines K L Ty B.S r disj refl X.val Y.val X.property Y.property (fun q =>
         ((can_spec K _ q).symm.trans (hcc _ _ eq q)).trans (can_spec K _ q))⟩

/-- the concrete parameter value is a cardinal strong limit -/
theorem params_cardStrong (K : Classical') : CardStrong (NFPO.params K) := fun R hR =>
  match BethS.strong_limit K R hR.2 with
  | ⟨_, ⟨f, hf⟩, ⟨⟨h, hh⟩, _⟩⟩ => ⟨fun Q => h (fun b => ∃ r, f r = b ∧ Q r), fun Q Q' e r =>
      have e2 := congrFun (hh _ _ e) (f r)
      ⟨fun hq => match (show ∃ r', f r' = f r ∧ Q' r' from e2 ▸ ⟨r, rfl, hq⟩) with
        | ⟨_, hr', hq'⟩ => (hf _ _ hr') ▸ hq',
       fun hq => match (show ∃ r', f r' = f r ∧ Q r' from e2.symm ▸ ⟨r, rfl, hq⟩) with
        | ⟨_, hr', hq'⟩ => (hf _ _ hr') ▸ hq'⟩⟩

end NFCS

end Found

#print axioms Found.NFCS.lab_determines
#print axioms Found.NFCS.bound_of_small
#print axioms Found.NFCS.params_cardStrong
