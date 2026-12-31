/-
  T127 (core, slice OP5). found/OP5 — Glue types and univalence paths
  (Orton–Pitts).  The strictification property of the topos (a partial type
  on a cofibrant φ, isomorphic on φ to a total type B, extends to a total
  type isomorphic to B, strictly agreeing with the partial type on φ) is a
  hypothesis (Strict), never a Lean axiom; Cubical Agda's Glue is an
  instance (work/agda/Univalence.agda).  With gluing of partial elements of
  the universe on a disjunction (OrRec1):
  * ua: every isomorphism A ≅ B gives a path of types A ~> B over the
    interval (the line i ↦ Glue on the boundary φ_i = (i = 0 ∨ i = 1)),
  * the glued isomorphism at the start of the line is the given one (uaβ at
    the level of the glued equivalence).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.OP4

namespace Found

namespace OP

/-- isomorphisms of types -/
structure TIso (A B : Type) where
  to : A → B
  inv : B → A
  li : ∀ a, inv (to a) = a
  ri : ∀ b, to (inv b) = b

def TIso.refl (A : Type) : TIso A A := ⟨fun a => a, fun a => a, fun _ => rfl, fun _ => rfl⟩

/-- gluing partial elements of Type 1 on a disjunction -/
structure OrRec1 where
  glue : ∀ {φ ψ : Prop} {A : Type 1} (f : φ → A) (g : ψ → A), (∀ h h', f h = g h') → (φ ∨ ψ) → A
  glue_l : ∀ {φ ψ : Prop} {A : Type 1} (f : φ → A) (g : ψ → A) (e : ∀ h h', f h = g h') (h : φ),
    glue f g e (.inl h) = f h
  glue_r : ∀ {φ ψ : Prop} {A : Type 1} (f : φ → A) (g : ψ → A) (e : ∀ h h', f h = g h') (h : ψ),
    glue f g e (.inr h) = g h

/-- strictification: Glue types -/
structure Strict (J : Interval) (C : Cof J) where
  G : (φ : Prop) → C.isCof φ → (T : φ → Type) → (B : Type) → ((h : φ) → TIso (T h) B) → Type
  eqT : ∀ φ hφ T B f (h : φ), T h = G φ hφ T B f
  iso : ∀ φ hφ T B f, TIso (G φ hφ T B f) B
  iso_ext : ∀ φ hφ T B f (h : φ) (x : T h), (iso φ hφ T B f).to (castT (eqT φ hφ T B f h) x) = (f h).to x

section ua

variable {J : Interval} {C : Cof J} (O1 : OrRec1) (S : Strict J C) {A B : Type} (e : TIso A B)

/-- the boundary of the interval -/
def bd (J : Interval) (i : J.I) : Prop := i = J.i0 ∨ i = J.i1

theorem cof_bd (i : J.I) : C.isCof (bd J i) := C.or (C.eq0 i) (C.eq1 i)

/-- the partial type with its isomorphism to B on the boundary: (A, e) at 0, (B, id) at 1 -/
def bdPart (i : J.I) : bd J i → (X : Type) × TIso X B :=
  O1.glue (fun _ => ⟨A, e⟩) (fun _ => ⟨B, TIso.refl B⟩) (fun e0 e1 => absurd (e0.symm.trans e1) J.ne)

/-- the Glue line -/
def uaLine (i : J.I) : Type :=
  S.G (bd J i) (cof_bd i) (fun h => (bdPart O1 e i h).1) B (fun h => (bdPart O1 e i h).2)

theorem bdPart_0 : bdPart O1 e J.i0 (Or.inl rfl) = ⟨A, e⟩ := O1.glue_l _ _ _ rfl

theorem bdPart_1 : bdPart O1 e J.i1 (Or.inr rfl) = ⟨B, TIso.refl B⟩ := O1.glue_r _ _ _ rfl

/-- paths of types over the interval -/
structure TPath (J : Interval) (A B : Type) where
  p : J.I → Type
  src : p J.i0 = A
  tgt : p J.i1 = B

/-- univalence as a path of types over the interval -/
def ua : TPath J A B where
  p := uaLine O1 S e
  src := (S.eqT _ _ _ _ _ (Or.inl rfl)).symm.trans (congrArg Sigma.fst (bdPart_0 O1 e))
  tgt := (S.eqT _ _ _ _ _ (Or.inr rfl)).symm.trans (congrArg Sigma.fst (bdPart_1 O1 e))

/-- the isomorphism glued at a boundary point -/
theorem glued_iso_at (i : J.I) (h : bd J i) (x : (bdPart O1 e i h).1) :
    (S.iso _ (cof_bd i) (fun h => (bdPart O1 e i h).1) B (fun h => (bdPart O1 e i h).2)).to
      (castT (S.eqT _ (cof_bd i) (fun h => (bdPart O1 e i h).1) B (fun h => (bdPart O1 e i h).2) h) x) =
      (bdPart O1 e i h).2.to x :=
  S.iso_ext (bd J i) (cof_bd i) (fun h => (bdPart O1 e i h).1) B (fun h => (bdPart O1 e i h).2) h x

theorem sig_to {A B : Type} {e : TIso A B} (b : (X : Type) × TIso X B) (hb : b = ⟨A, e⟩) (a : A) :
    b.2.to (castT (congrArg Sigma.fst hb).symm a) = e.to a := by
  cases hb; rfl

/-- uaβ, at the level of the glued isomorphism: at the start of the line it is e -/
theorem ua_beta_iso (a : A) :
    (S.iso _ (cof_bd J.i0) (fun h => (bdPart O1 e J.i0 h).1) B (fun h => (bdPart O1 e J.i0 h).2)).to (castT (S.eqT _ (cof_bd J.i0) (fun h => (bdPart O1 e J.i0 h).1) B
      (fun h => (bdPart O1 e J.i0 h).2) (Or.inl rfl)) (castT (congrArg Sigma.fst (bdPart_0 O1 e)).symm a)) = e.to a := by
  rw [glued_iso_at O1 S e J.i0 (Or.inl rfl)]
  exact sig_to _ (bdPart_0 O1 e) a

end ua

end OP

end Found

#print axioms Found.OP.uaLine
#print axioms Found.OP.ua
#print axioms Found.OP.glued_iso_at
#print axioms Found.OP.ua_beta_iso
#print axioms Found.OP.cof_bd
#print axioms Found.OP.bdPart_0
#print axioms Found.OP.bdPart_1
#print axioms Found.OP.sig_to
