/-
  T106 (b), slice N4b. found/NFStruct — paths, structural permutations,
  allowable permutations and supports of the tangled-type construction
  (con-nf), over a parameter value P (found/NFParamsO), in the classical point:
  * paths from a type level α down to the base, descending along ltΛ;
  * structural permutations at α: a base permutation for every path, with
    the group laws pointwise, and derivatives along β < α;
  * small sets: closed under injections, images by base permutations,
    and symmetric differences compose (near-litter transitivity);
  * allowable permutations at α, given lower tangle data at every β < α
    (tangles, an action, and an f-map `fuzz` into litters): the derivatives
    are allowable and the f-maps are respected up to small differences;
    allowable permutations contain 1 and are closed under products and
    inverses;
  * supports: a small set of addresses (path, atom) whose pointwise fixer
    fixes the object; the image of a support under π supports π • x.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.NFBase

namespace Found

namespace NFS

open CP WO Card NFP NFPO NFB

variable (K : Classical') (P : ParamsO)

/-! ## paths and structural permutations -/

inductive Path (P : ParamsO) : P.Λ → Type where
  | bot (α : P.Λ) : Path P α
  | cons {α : P.Λ} (β : P.Λ) (h : P.ltΛ β α) (p : Path P β) : Path P α

def StrPerm (α : P.Λ) : Type := Path P α → BPerm P

def SOne (α : P.Λ) : StrPerm P α := fun _ => BPerm.one P
def SMul {α : P.Λ} (π ρ : StrPerm P α) : StrPerm P α := fun A => BPerm.mul P (π A) (ρ A)
def SInv {α : P.Λ} (π : StrPerm P α) : StrPerm P α := fun A => BPerm.inv P (π A)

/-- pointwise equality of structural permutations -/
def SEq {α : P.Λ} (π ρ : StrPerm P α) : Prop := ∀ A a, (π A).f a = (ρ A).f a

theorem smul_assoc {α : P.Λ} (π ρ σ : StrPerm P α) : SEq P (SMul P (SMul P π ρ) σ) (SMul P π (SMul P ρ σ)) :=
  fun _ _ => rfl
theorem sone_mul {α : P.Λ} (π : StrPerm P α) : SEq P (SMul P (SOne P α) π) π := fun _ _ => rfl
theorem smul_one {α : P.Λ} (π : StrPerm P α) : SEq P (SMul P π (SOne P α)) π := fun _ _ => rfl
theorem smul_inv {α : P.Λ} (π : StrPerm P α) : SEq P (SMul P π (SInv P π)) (SOne P α) := fun A a => (π A).gf a
theorem sinv_mul {α : P.Λ} (π : StrPerm P α) : SEq P (SMul P (SInv P π) π) (SOne P α) := fun A a => (π A).fg a

/-- the derivative along β < α -/
def deriv {α β : P.Λ} (π : StrPerm P α) (h : P.ltΛ β α) : StrPerm P β := fun A => π (.cons β h A)

theorem deriv_one {α β : P.Λ} (h : P.ltΛ β α) : deriv P (SOne P α) h = SOne P β := rfl
theorem deriv_mul {α β : P.Λ} (π ρ : StrPerm P α) (h : P.ltΛ β α) :
    deriv P (SMul P π ρ) h = SMul P (deriv P π h) (deriv P ρ h) := rfl
theorem deriv_inv {α β : P.Λ} (π : StrPerm P α) (h : P.ltΛ β α) :
    deriv P (SInv P π) h = SInv P (deriv P π h) := rfl

/-! ## small sets -/

theorem small_of_inj {A B : Type} (f : A → B) (hf : Inj f) (hB : Small P B) : Small P A :=
  match hB.1 with
  | ⟨g, hg⟩ => ⟨⟨fun a => g (f a), fun _ _ e => hf _ _ (hg _ _ e)⟩,
      fun ⟨k, hk⟩ => hB.2 ⟨fun x => f (k x), fun _ _ e => hk _ _ (hf _ _ e)⟩⟩

theorem symm_small (S T : Atom P → Prop) (h : Small P (SymDiff P S T)) : Small P (SymDiff P T S) :=
  small_of_inj P (fun x => ⟨x.val, x.property.elim Or.inr Or.inl⟩) (fun x y e => Subtype.ext (by have e' := congrArg Subtype.val e; exact e')) h

theorem congr_small (S S' T : Atom P → Prop) (e : ∀ a, S a ↔ S' a) (h : Small P (SymDiff P S T)) :
    Small P (SymDiff P S' T) :=
  small_of_inj P (fun x => ⟨x.val, x.property.elim (fun h => Or.inl ⟨(e _).2 h.1, h.2⟩)
      (fun h => Or.inr ⟨h.1, fun h' => h.2 ((e _).1 h')⟩)⟩)
    (fun x y e => Subtype.ext (by have e' := congrArg Subtype.val e; exact e')) h

/-- the atom underlying an element of a sum of two symmetric differences -/
def proj {S T U V : Atom P → Prop} : SymDiff P S T ⊕ SymDiff P U V → Atom P
  | .inl x => x.val
  | .inr x => x.val

include K in
/-- near-litter transitivity: S Δ U ⊆ (S Δ T) ∪ (T Δ U) -/
theorem trans_small (S T U : Atom P → Prop) (h1 : Small P (SymDiff P S T)) (h2 : Small P (SymDiff P T U)) :
    Small P (SymDiff P S U) := by
  have ex : ∀ x : SymDiff P S U, ∃ s : SymDiff P S T ⊕ SymDiff P T U, proj P s = x.val := fun x =>
    (K.lem (T x.val)).elim
      (fun ht => x.property.elim (fun h => ⟨.inr ⟨x.val, Or.inl ⟨ht, h.2⟩⟩, rfl⟩)
        (fun h => ⟨.inl ⟨x.val, Or.inr ⟨ht, h.2⟩⟩, rfl⟩))
      (fun hn => x.property.elim (fun h => ⟨.inl ⟨x.val, Or.inl ⟨h.1, hn⟩⟩, rfl⟩)
        (fun h => ⟨.inr ⟨x.val, Or.inr ⟨h.1, hn⟩⟩, rfl⟩))
  have hs := small_sum K P _ _ h1 h2
  exact small_of_inj P (fun x => K.ch (fun s => proj P s = x.val) (ex x)) (fun x y e => by
    have hx := K.ch_spec (fun s => proj P s = x.val) (ex x)
    have hy := K.ch_spec (fun s => proj P s = y.val) (ex y)
    have e' : K.ch (fun s => proj P s = x.val) (ex x) = K.ch (fun s => proj P s = y.val) (ex y) := e
    rw [e'] at hx
    exact Subtype.ext (hx.symm.trans hy)) hs

/-- images under a base permutation preserve small symmetric differences -/
theorem img_small (π : BPerm P) (S T : Atom P → Prop) (h : Small P (SymDiff P S T)) :
    Small P (SymDiff P (img P π.g S) (img P π.g T)) :=
  small_of_inj P (fun x => ⟨π.g x.val, x.property⟩) (fun x y e => Subtype.ext (by
    have e' : π.g x.val = π.g y.val := congrArg Subtype.val e
    have := congrArg π.f e'
    rw [π.fg, π.fg] at this
    exact this)) h

theorem img_img (π : BPerm P) (S : Atom P → Prop) (a : Atom P) : img P π.f (img P π.g S) a ↔ S a := by
  show S (π.g (π.f a)) ↔ S a
  rw [π.gf]

/-! ## lower tangle data and allowable permutations -/

/-- a set S of atoms is near the litter i -/
def NearTo (S : Atom P → Prop) (i : P.μ) : Prop := Small P (SymDiff P S (litter P i))

/-- tangle data at a lower level β: tangles with an equivalence (their equality), allowable
  permutations acting on them (laws for allowable permutations, up to the equivalence), f-map -/
structure Lower (β : P.Λ) where
  T : Type
  eqv : T → T → Prop
  eqv_refl : ∀ t, eqv t t
  eqv_symm : ∀ {t t'}, eqv t t' → eqv t' t
  eqv_trans : ∀ {t t' t''}, eqv t t' → eqv t' t'' → eqv t t''
  act : StrPerm P β → T → T
  Allow : StrPerm P β → Prop
  allow_one : Allow (SOne P β)
  allow_mul : ∀ π ρ, Allow π → Allow ρ → Allow (SMul P π ρ)
  allow_inv : ∀ π, Allow π → Allow (SInv P π)
  allow_ext : ∀ π ρ, SEq P π ρ → Allow π → Allow ρ
  act_resp : ∀ π, Allow π → ∀ {t t'}, eqv t t' → eqv (act π t) (act π t')
  act_ext : ∀ π ρ, Allow π → Allow ρ → SEq P π ρ → ∀ t, eqv (act π t) (act ρ t)
  act_one : ∀ t, eqv (act (SOne P β) t) t
  act_mul : ∀ π ρ, Allow π → Allow ρ → ∀ t, eqv (act (SMul P π ρ) t) (act ρ (act π t))
  fuzz : T → P.μ
  fuzz_resp : ∀ {t t'}, eqv t t' → fuzz t = fuzz t'

variable {P}

/-- the base permutation acting on the litters at level γ < α -/
def atLit {α γ : P.Λ} (π : StrPerm P α) (h : P.ltΛ γ α) : BPerm P := π (.cons γ h (.bot γ))

/-- allowable permutations at α, given lower data L at every β < α -/
def Allowable {α : P.Λ} (L : ∀ β, P.ltΛ β α → Lower P β) (π : StrPerm P α) : Prop :=
  (∀ β h, (L β h).Allow (deriv P π h)) ∧
  (∀ β hβ γ (hγ : P.ltΛ γ α), β ≠ γ → ∀ t : (L β hβ).T,
    NearTo P (img P (atLit π hγ).g (litter P ((L β hβ).fuzz t))) ((L β hβ).fuzz ((L β hβ).act (deriv P π hβ) t)))

include K in
theorem allowable_one {α : P.Λ} (L : ∀ β, P.ltΛ β α → Lower P β) : Allowable L (SOne P α) :=
  ⟨fun β h => (L β h).allow_one, fun β hβ γ hγ _ t => by
    show Small P (SymDiff P (litter P ((L β hβ).fuzz t)) (litter P ((L β hβ).fuzz ((L β hβ).act (SOne P β) t))))
    rw [(L β hβ).fuzz_resp ((L β hβ).act_one t)]
    exact small_empty K P _ (symm_self_empty P _)⟩

include K in
theorem allowable_mul {α : P.Λ} (L : ∀ β, P.ltΛ β α → Lower P β) (π ρ : StrPerm P α)
    (hπ : Allowable L π) (hρ : Allowable L ρ) : Allowable L (SMul P π ρ) :=
  ⟨fun β h => (L β h).allow_mul _ _ (hπ.1 β h) (hρ.1 β h), fun β hβ γ hγ ne t => by
    let Lb := L β hβ
    have e1 := img_small P (atLit ρ hγ) _ _ (hπ.2 β hβ γ hγ ne t)
    have e2 := hρ.2 β hβ γ hγ ne (Lb.act (deriv P π hβ) t)
    have e3 := trans_small K P _ _ _ e1 e2
    show Small P (SymDiff P (img P (atLit ρ hγ).g (img P (atLit π hγ).g (litter P (Lb.fuzz t))))
      (litter P (Lb.fuzz (Lb.act (SMul P (deriv P π hβ) (deriv P ρ hβ)) t))))
    rw [Lb.fuzz_resp (Lb.act_mul _ _ (hπ.1 β hβ) (hρ.1 β hβ) t)]
    exact e3⟩

theorem allowable_inv {α : P.Λ} (L : ∀ β, P.ltΛ β α → Lower P β) (π : StrPerm P α)
    (hπ : Allowable L π) : Allowable L (SInv P π) :=
  ⟨fun β h => (L β h).allow_inv _ (hπ.1 β h), fun β hβ γ hγ ne t => by
    let Lb := L β hβ
    let s := Lb.act (SInv P (deriv P π hβ)) t
    have back : Lb.fuzz (Lb.act (deriv P π hβ) s) = Lb.fuzz t := by
      have hd := hπ.1 β hβ
      have hi := Lb.allow_inv _ hd
      exact Lb.fuzz_resp (Lb.eqv_trans (Lb.eqv_symm (Lb.act_mul _ _ hi hd t))
        (Lb.eqv_trans (Lb.act_ext _ (SOne P β) (Lb.allow_mul _ _ hi hd) Lb.allow_one (sinv_mul P _) t) (Lb.act_one t)))
    have e1 := hπ.2 β hβ γ hγ ne s
    rw [back] at e1
    have e2 := img_small P (BPerm.inv P (atLit π hγ)) _ _ e1
    have e3 := congr_small P _ _ _ (img_img P (atLit π hγ) (litter P (Lb.fuzz s))) e2
    exact symm_small P _ _ e3⟩

/-! ## supports -/

abbrev Addr (α : P.Λ) : Type := Path P α × Atom P

def actA {α : P.Λ} (π : StrPerm P α) (s : Addr α) : Addr α := (s.1, (π s.1).f s.2)

/-- a type with an action of structural permutations at α -/
structure Act (α : P.Λ) where
  X : Type
  act : StrPerm P α → X → X
  act_ext : ∀ π ρ, SEq P π ρ → ∀ x, act π x = act ρ x
  act_mul : ∀ π ρ x, act (SMul P π ρ) x = act ρ (act π x)

def Supports {α : P.Λ} (M : Act α) (S : Addr α → Prop) (x : M.X) : Prop :=
  Small P {s // S s} ∧ ∀ π, (∀ s, S s → actA π s = s) → M.act π x = x

/-- the image of a set of addresses under π -/
def imgA {α : P.Λ} (π : StrPerm P α) (S : Addr α → Prop) : Addr α → Prop := fun s => S (actA (SInv P π) s)

theorem actA_inv {α : P.Λ} (π : StrPerm P α) (s : Addr α) : actA (SInv P π) (actA π s) = s := by
  show (s.1, (π s.1).g ((π s.1).f s.2)) = s
  rw [(π s.1).gf]

theorem actA_inv' {α : P.Λ} (π : StrPerm P α) (s : Addr α) : actA π (actA (SInv P π) s) = s := by
  show (s.1, (π s.1).f ((π s.1).g s.2)) = s
  rw [(π s.1).fg]

theorem actA_mul {α : P.Λ} (π ρ : StrPerm P α) (s : Addr α) : actA (SMul P π ρ) s = actA ρ (actA π s) := rfl

/-- if S supports x then π S supports π • x -/
theorem supports_act {α : P.Λ} (M : Act α) (S : Addr α → Prop) (x : M.X) (h : Supports M S x)
    (π : StrPerm P α) : Supports M (imgA π S) (M.act π x) := by
  refine ⟨small_of_inj P (fun s => ⟨actA (SInv P π) s.val, s.property⟩) (fun s t e => Subtype.ext (by
    have e' : actA (SInv P π) s.val = actA (SInv P π) t.val := congrArg Subtype.val e
    have := congrArg (actA π) e'
    rw [actA_inv', actA_inv'] at this
    exact this)) h.1, fun ρ hρ => ?_⟩
  let σ := SMul P (SMul P π ρ) (SInv P π)
  have fix : ∀ s, S s → actA σ s = s := fun s hs => by
    have hs' : imgA π S (actA π s) := by
      show S (actA (SInv P π) (actA π s))
      rw [actA_inv]
      exact hs
    show actA (SInv P π) (actA ρ (actA π s)) = s
    rw [hρ _ hs', actA_inv]
  have hσ := h.2 σ fix
  have e : SEq P (SMul P σ π) (SMul P π ρ) := fun A a => by
    show (π A).f ((π A).g ((ρ A).f ((π A).f a))) = (ρ A).f ((π A).f a)
    rw [(π A).fg]
  rw [← M.act_mul, ← M.act_ext _ _ e, M.act_mul, hσ]

end NFS

end Found

#print axioms Found.NFS.smul_assoc
#print axioms Found.NFS.smul_inv
#print axioms Found.NFS.sinv_mul
#print axioms Found.NFS.deriv_mul
#print axioms Found.NFS.deriv_inv
#print axioms Found.NFS.small_of_inj
#print axioms Found.NFS.symm_small
#print axioms Found.NFS.congr_small
#print axioms Found.NFS.trans_small
#print axioms Found.NFS.img_small
#print axioms Found.NFS.img_img
#print axioms Found.NFS.allowable_one
#print axioms Found.NFS.allowable_mul
#print axioms Found.NFS.allowable_inv
#print axioms Found.NFS.actA_inv
#print axioms Found.NFS.supports_act
#print axioms Found.NFS.sone_mul
#print axioms Found.NFS.smul_one
#print axioms Found.NFS.deriv_one
#print axioms Found.NFS.actA_inv'
#print axioms Found.NFS.actA_mul
