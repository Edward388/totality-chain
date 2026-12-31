/-
  T127 (core, slice OP4). found/OP4 — fibrations are closed under Σ and
  path types (Orton–Pitts).  For Σ: fill in the base family, then compose
  in the fibre family along the filled path.  For paths: compose in A with
  the extra faces j = i0 and j = i1 (glued by OrRec); comparing paths uses
  function extensionality on the interval, taken as a hypothesis (a field of
  FunI, true in every topos), never a Lean axiom.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.OP3

namespace Found

namespace OP

/-- function extensionality for maps out of the interval -/
structure FunI (J : Interval) where
  ext : ∀ {A : Type} {f g : J.I → A}, (∀ i, f i = g i) → f = g

theorem sigma_cast {α : Type} {P : α → Type} (x : (a : α) × P a) {a' : α} (e : x.1 = a') :
    (⟨a', castT (congrArg P e) x.2⟩ : (a : α) × P a) = x := by
  cases x with
  | mk a b => cases e; rfl

theorem pair_cast {α : Type} {P : α → Type} {x x0 : (a : α) × P a} {a1 : α}
    (hx : x = x0) (e1 : x.1 = a1) (e2 : x0.1 = a1) :
    castT (congrArg P e1) x.2 = castT (congrArg P e2) x0.2 := by
  cases hx; rfl

section sigma

variable {J : Interval} {C : Cof J} (O : OrRec)
variable {Γ : Type} {A : Γ → Type} {B : ((γ : Γ) × A γ) → Type} (FA : Fib J C A) (FB : Fib J C B)

/-- the filled path in the base -/
def sigBase (p : J.I → Γ) (φ : Prop) (hφ : C.isCof φ) (u : (i : J.I) → φ → (a : A (p i)) × B ⟨p i, a⟩)
    (x0 : (a : A (p J.i0)) × B ⟨p J.i0, a⟩) (hu : ∀ h, u J.i0 h = x0) (j : J.I) : A (p j) :=
  fill O FA p φ hφ (fun i h => (u i h).1) x0.1 (fun h => congrArg Sigma.fst (hu h)) j

section sig
variable (p : J.I → Γ) (φ : Prop) (hφ : C.isCof φ) (u : (i : J.I) → φ → (a : A (p i)) × B ⟨p i, a⟩)
  (x0 : (a : A (p J.i0)) × B ⟨p J.i0, a⟩) (hu : ∀ h, u J.i0 h = x0)

/-- the filled path, as a path in Σ γ, A γ -/
def sigQ (i : J.I) : (γ : Γ) × A γ := ⟨p i, sigBase O FA p φ hφ u x0 hu i⟩

theorem sigFE (i : J.I) (h : φ) : (u i h).1 = sigBase O FA p φ hφ u x0 hu i :=
  (fill_ext O FA p φ hφ (fun i h => (u i h).1) x0.1 (fun h => congrArg Sigma.fst (hu h)) i h).symm

theorem sigFS : x0.1 = sigBase O FA p φ hφ u x0 hu J.i0 :=
  (fill_start O FA p φ hφ (fun i h => (u i h).1) x0.1 (fun h => congrArg Sigma.fst (hu h))).symm

def sigV (i : J.I) (h : φ) : B (sigQ O FA p φ hφ u x0 hu i) :=
  castT (congrArg (fun a => B ⟨p i, a⟩) (sigFE O FA p φ hφ u x0 hu i h)) (u i h).2

def sigB0 : B (sigQ O FA p φ hφ u x0 hu J.i0) :=
  castT (congrArg (fun a => B ⟨p J.i0, a⟩) (sigFS O FA p φ hφ u x0 hu)) x0.2

theorem sigHv (h : φ) : sigV O FA p φ hφ u x0 hu J.i0 h = sigB0 O FA p φ hφ u x0 hu :=
  pair_cast (P := fun a => B ⟨p J.i0, a⟩) (hu h) (sigFE O FA p φ hφ u x0 hu J.i0 h) (sigFS O FA p φ hφ u x0 hu)

end sig

/-- composition in Σ -/
def sigComp (p : J.I → Γ) : Comp J C (fun i => (a : A (p i)) × B ⟨p i, a⟩) where
  c φ hφ u x0 hu := ⟨sigBase O FA p φ hφ u x0 hu J.i1, (FB (sigQ O FA p φ hφ u x0 hu)).c φ hφ
    (sigV O FA p φ hφ u x0 hu) (sigB0 O FA p φ hφ u x0 hu) (sigHv O FA p φ hφ u x0 hu)⟩
  ext φ hφ u x0 hu h := by
    show (⟨sigBase O FA p φ hφ u x0 hu J.i1, (FB (sigQ O FA p φ hφ u x0 hu)).c φ hφ
      (sigV O FA p φ hφ u x0 hu) (sigB0 O FA p φ hφ u x0 hu) (sigHv O FA p φ hφ u x0 hu)⟩ :
        (a : A (p J.i1)) × B ⟨p J.i1, a⟩) = u J.i1 h
    rw [(FB (sigQ O FA p φ hφ u x0 hu)).ext _ _ _ _ _ h]
    exact sigma_cast (P := fun a => B ⟨p J.i1, a⟩) (u J.i1 h) (sigFE O FA p φ hφ u x0 hu J.i1 h)

/-- Σ of fibrations is a fibration -/
def fibSigma : Fib J C (fun γ => (a : A γ) × B ⟨γ, a⟩) := fun p => sigComp O FA FB p

end sigma

section paths

variable {J : Interval} {C : Cof J} (O : OrRec) (FE : FunI J)
variable {Γ : Type} {A : Γ → Type} (FA : Fib J C A)

/-- the family of path types over Σ γ, A γ × A γ -/
def PathFam (J : Interval) {Γ : Type} {A : Γ → Type} (z : (γ : Γ) × (A γ × A γ)) : Type := Path J (A z.1) z.2.1 z.2.2

/-- the partial element on φ ∨ (j = i0 ∨ j = i1) -/
def pathPE (p : J.I → (γ : Γ) × (A γ × A γ)) (φ : Prop) (u : (i : J.I) → φ → PathFam J (A := A) (p i)) (j : J.I)
    (i : J.I) : (φ ∨ (j = J.i0 ∨ j = J.i1)) → A (p i).1 :=
  O.glue (fun h => (u i h).p j)
    (O.glue (fun e0 => (p i).2.1) (fun e1 => (p i).2.2) (fun e0 e1 => absurd (e0.symm.trans e1) J.ne))
    (fun h ee => by
      cases ee with
      | inl e0 => rw [O.glue_l _ _ _ e0, e0]; exact (u i h).src
      | inr e1 => rw [O.glue_r _ _ _ e1, e1]; exact (u i h).tgt)

theorem cof_ends (C : Cof J) (j : J.I) : C.isCof (j = J.i0 ∨ j = J.i1) := C.or (C.eq0 j) (C.eq1 j)

/-- composition of paths, pointwise in j -/
def pathAt (p : J.I → (γ : Γ) × (A γ × A γ)) (φ : Prop) (hφ : C.isCof φ)
    (u : (i : J.I) → φ → PathFam J (A := A) (p i)) (q0 : PathFam J (A := A) (p J.i0)) (hu : ∀ h, u J.i0 h = q0)
    (j : J.I) : A (p J.i1).1 :=
  (FA (fun i => (p i).1)).c (φ ∨ (j = J.i0 ∨ j = J.i1)) (C.or hφ (cof_ends C j)) (pathPE O p φ u j) (q0.p j)
    (fun hh => by
      unfold pathPE
      cases hh with
      | inl h => rw [O.glue_l _ _ _ h, hu h]
      | inr ee => cases ee with
        | inl e0 => rw [O.glue_r _ _ _ (.inl e0), O.glue_l _ _ _ e0, e0]; exact q0.src.symm
        | inr e1 => rw [O.glue_r _ _ _ (.inr e1), O.glue_r _ _ _ e1, e1]; exact q0.tgt.symm)

/-- composition in path types -/
def pathComp (p : J.I → (γ : Γ) × (A γ × A γ)) : Comp J C (fun i => PathFam J (A := A) (p i)) where
  c φ hφ u q0 hu := ⟨pathAt O FA p φ hφ u q0 hu,
    by
      unfold pathAt
      rw [(FA _).ext _ _ _ _ _ (.inr (.inl rfl)), pathPE, O.glue_r _ _ _ (.inl rfl), O.glue_l _ _ _ rfl],
    by
      unfold pathAt
      rw [(FA _).ext _ _ _ _ _ (.inr (.inr rfl)), pathPE, O.glue_r _ _ _ (.inr rfl), O.glue_r _ _ _ rfl]⟩
  ext φ hφ u q0 hu h := by
    have e : pathAt O FA p φ hφ u q0 hu = (u J.i1 h).p := FE.ext (fun j => by
      unfold pathAt
      rw [(FA _).ext _ _ _ _ _ (.inl h), pathPE, O.glue_l _ _ _ h])
    cases hq : u J.i1 h with
    | mk pp s t =>
      rw [hq] at e
      show (⟨pathAt O FA p φ hφ u q0 hu, _, _⟩ : Path J (A (p J.i1).1) _ _) = ⟨pp, s, t⟩
      cases e
      rfl

/-- path types of a fibration form a fibration -/
def fibPath : Fib J C (PathFam J (A := A)) := fun p => pathComp O FE FA p

end paths

end OP

end Found

#print axioms Found.OP.sigma_cast
#print axioms Found.OP.pair_cast
#print axioms Found.OP.sigComp
#print axioms Found.OP.fibSigma
#print axioms Found.OP.pathComp
#print axioms Found.OP.fibPath
#print axioms Found.OP.sigFE
#print axioms Found.OP.sigFS
#print axioms Found.OP.sigHv
#print axioms Found.OP.cof_ends
