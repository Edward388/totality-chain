/-
  T106 (b), slice N4d(iii). found/NFOrbit — in the classical point, the
  per-support bound (found/NFReduce) reduces to an orbit bound:
  * a t-set supported by S has extensions invariant under every allowable
    permutation fixing S (they are unions of orbits);
  * if the orbits of the lower tangles under the S-fixing allowable
    permutations have a set of labels R (labels of different levels are
    different) whose power set is coded into μ (injectively up to ↔), then
    the t-sets supported by S inject into μ: a t-set is determined by the
    set of labels of orbits meeting its extensions; the code is made
    extensional by an extensional choice of a canonical representative.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.NFReduce

namespace Found

namespace NFO

open CP WO Card NFP NFPO NFB NFS NFL NFA NFT NFU NFR NFC

variable (K : Classical') {P : ParamsO} {α : P.Λ}
  (L : ∀ β, P.ltΛ β α → Lower P β) (Ty : ∀ γ (h : P.ltΛ γ α), Typed (L γ h))

/-- the orbit relation of S-fixing allowable permutations on β-tangles -/
def Orb (S : Addr (P := P) α → Prop) (β : P.Λ) (h : P.ltΛ β α) (t t' : (L β h).T) : Prop :=
  ∃ ρ, ∃ _ : Allowable L ρ, (∀ s, S s → actA ρ s = s) ∧ (L β h).eqv ((L β h).act (deriv P ρ h) t) t'

/-- extensions of a supported t-set are unions of orbits -/
theorem invariant (Y : Pre K L Ty) (S : Addr (P := P) α → Prop) (hY : SuppT K L Ty Y S)
    (β : P.Λ) (h : P.ltΛ β α) (t t' : (L β h).T) (ho : Orb L S β h t t') (ht : Y.E β h t) : Y.E β h t' :=
  match ho with
  | ⟨ρ, hρ, fix, e⟩ =>
    have hd := hρ.1 β h
    have p := (hY.2 ρ hρ fix β h ((L β h).act (deriv P ρ h) t)).1
      (Y.resp β h _ _ ((L β h).eqv_symm (act_inv_l (L β h) _ hd t)) ht)
    Y.resp β h _ _ e p

/-- the orbit bound for a support S -/
def OrbitBound (S : Addr (P := P) α → Prop) : Prop :=
  ∃ (R : Type) (r : ∀ β (h : P.ltΛ β α), (L β h).T → R),
    (∀ β h t β' h' t', r β h t = r β' h' t' → β = β') ∧
    (∀ β h t t', r β h t = r β h t' → Orb L S β h t t') ∧
    ∃ c : (R → Prop) → P.μ, ∀ Q Q', c Q = c Q' → ∀ q, Q q ↔ Q' q

/-- an extensional canonical representative of a predicate -/
def can {R : Type} (Q : R → Prop) : R → Prop := K.ch (fun Q' : R → Prop => ∀ q, Q' q ↔ Q q) ⟨Q, fun _ => Iff.rfl⟩

theorem can_spec {R : Type} (Q : R → Prop) : ∀ q, can K Q q ↔ Q q :=
  K.ch_spec (fun Q' : R → Prop => ∀ q, Q' q ↔ Q q) ⟨Q, fun _ => Iff.rfl⟩

theorem can_ext {R : Type} (Q Q' : R → Prop) (h : ∀ q, Q q ↔ Q' q) : can K Q = can K Q' :=
  K.ch_ext _ _ _ _ (fun _ => ⟨fun x q => (x q).trans (h q), fun x q => (x q).trans (h q).symm⟩)

/-- the orbit bound gives the per-support bound -/
theorem bound_of_orbits (hO : ∀ B : SSet P (Addr (P := P) α), OrbitBound L B.S) : Bound K L Ty := fun B =>
  match hO B with
  | ⟨R, r, disj, refl, c, hc⟩ =>
    let lab : Pre K L Ty → R → Prop := fun X q => ∃ β h t, r β h t = q ∧ X.E β h t
    ⟨fun X => c (can K (lab X.val)),
     fun X Y e => congrArg c (can_ext K _ _ (fun q =>
       ⟨fun ⟨β, h, t, hq, ht⟩ => ⟨β, h, t, hq, (e β h t).1 ht⟩,
        fun ⟨β, h, t, hq, ht⟩ => ⟨β, h, t, hq, (e β h t).2 ht⟩⟩)),
     fun X Y eq => by
       have hQ := hc _ _ eq
       have hl : ∀ q, lab X.val q ↔ lab Y.val q := fun q =>
         ((can_spec K _ q).symm.trans (hQ q)).trans (can_spec K _ q)
       intro β h t
       constructor
       · intro ht
         match (hl _).1 ⟨β, h, t, rfl, ht⟩ with
         | ⟨β', h', t', hq, ht'⟩ =>
           have eb := disj _ _ _ _ _ _ hq
           subst eb
           exact invariant K L Ty Y.val B.S Y.property _ _ t' t (refl _ _ _ _ hq) ht'
       · intro ht
         match (hl _).2 ⟨β, h, t, rfl, ht⟩ with
         | ⟨β', h', t', hq, ht'⟩ =>
           have eb := disj _ _ _ _ _ _ hq
           subst eb
           exact invariant K L Ty X.val B.S X.property _ _ t' t (refl _ _ _ _ hq) ht'⟩

end NFO

end Found

#print axioms Found.NFO.invariant
#print axioms Found.NFO.can_spec
#print axioms Found.NFO.can_ext
#print axioms Found.NFO.bound_of_orbits
