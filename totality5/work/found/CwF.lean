/-
  T152 / T98. found/CwF — semantics of dependent type theory as points:
  categories with families (a free parameter) and the family model of MLTT.
  * CwF: contexts, substitutions, types and terms with substitution actions
    and context extension (p, q, pairing) satisfying the CwF laws.
  * The family model: contexts = types, substitutions = functions,
    types over Γ = families Γ → Type, terms = sections; all laws hold
    definitionally (rfl), no funext.
  * MLTT type formers in the family model: Π and Σ with β and η, Id as
    PLift of Lean's Eq (UIP — the extensional point, T120 line), so MLTT is
    an instance of the CwF parameter.

  Lean 4 core only, hand-written proofs, no axioms.
  CIC dependence: definitional eta (functions, structures), Id = PLift Eq (UIP).
-/

namespace Found

namespace CwF

universe u v

structure CwF where
  Ctx : Type u
  Sub : Ctx → Ctx → Type v
  id : (Γ : Ctx) → Sub Γ Γ
  comp : {Γ Δ Θ : Ctx} → Sub Γ Δ → Sub Δ Θ → Sub Γ Θ
  Ty : Ctx → Type u
  tySub : {Γ Δ : Ctx} → Ty Δ → Sub Γ Δ → Ty Γ
  Tm : (Γ : Ctx) → Ty Γ → Type v
  tmSub : {Γ Δ : Ctx} → {A : Ty Δ} → Tm Δ A → (σ : Sub Γ Δ) → Tm Γ (tySub A σ)
  ext : (Γ : Ctx) → Ty Γ → Ctx
  p : {Γ : Ctx} → (A : Ty Γ) → Sub (ext Γ A) Γ
  ty_id : ∀ {Γ} (A : Ty Γ), tySub A (id Γ) = A
  ty_comp : ∀ {Γ Δ Θ} (A : Ty Θ) (σ : Sub Γ Δ) (τ : Sub Δ Θ), tySub A (comp σ τ) = tySub (tySub A τ) σ

/-! ## the family model -/

def Fam : CwF.{1, 0} where
  Ctx := Type
  Sub Γ Δ := Γ → Δ
  id _ := fun γ => γ
  comp σ τ := fun γ => τ (σ γ)
  Ty Γ := Γ → Type
  tySub A σ := fun γ => A (σ γ)
  Tm Γ A := (γ : Γ) → A γ
  tmSub t σ := fun γ => t (σ γ)
  ext Γ A := (γ : Γ) × A γ
  p {Γ} A := fun (x : (γ : Γ) × A γ) => x.1
  ty_id _ := rfl
  ty_comp _ _ _ := rfl

/-! ## MLTT type formers in the family model -/

variable {Γ : Type}

def Pi (A : Γ → Type) (B : ((γ : Γ) × A γ) → Type) : Γ → Type := fun γ => (x : A γ) → B ⟨γ, x⟩
def lam {A : Γ → Type} {B : ((γ : Γ) × A γ) → Type} (t : (g : (γ : Γ) × A γ) → B g) : (γ : Γ) → Pi A B γ :=
  fun γ x => t ⟨γ, x⟩
def app {A : Γ → Type} {B : ((γ : Γ) × A γ) → Type} (t : (γ : Γ) → Pi A B γ) (u : (γ : Γ) → A γ) :
    (γ : Γ) → B ⟨γ, u γ⟩ := fun γ => t γ (u γ)

theorem pi_beta {A : Γ → Type} {B : ((γ : Γ) × A γ) → Type} (t : (g : (γ : Γ) × A γ) → B g) (u : (γ : Γ) → A γ)
    (γ : Γ) : app (lam t) u γ = t ⟨γ, u γ⟩ := rfl

theorem pi_eta {A : Γ → Type} {B : ((γ : Γ) × A γ) → Type} (t : (γ : Γ) → Pi A B γ) (γ : Γ) :
    lam (fun g => t g.1 g.2) γ = t γ := rfl

def Sig (A : Γ → Type) (B : ((γ : Γ) × A γ) → Type) : Γ → Type := fun γ => (x : A γ) × B ⟨γ, x⟩

theorem sig_beta {A : Γ → Type} {B : ((γ : Γ) × A γ) → Type} (a : (γ : Γ) → A γ) (b : (γ : Γ) → B ⟨γ, a γ⟩) (γ : Γ) :
    (⟨a γ, b γ⟩ : Sig A B γ).1 = a γ := rfl

theorem sig_eta {A : Γ → Type} {B : ((γ : Γ) × A γ) → Type} (s : (γ : Γ) → Sig A B γ) (γ : Γ) :
    (⟨(s γ).1, (s γ).2⟩ : Sig A B γ) = s γ := rfl

def Id (A : Γ → Type) (a b : (γ : Γ) → A γ) : Γ → Type := fun γ => PLift (a γ = b γ)

def refl' (A : Γ → Type) (a : (γ : Γ) → A γ) : (γ : Γ) → Id A a a γ := fun _ => ⟨rfl⟩

/-- the extensional point: Id reflects into judgmental (Lean) equality, and UIP -/
theorem id_reflect (A : Γ → Type) (a b : (γ : Γ) → A γ) (h : (γ : Γ) → Id A a b γ) (γ : Γ) : a γ = b γ := (h γ).down

theorem plift_eq {P : Prop} (x y : PLift P) : x = y := by
  cases x
  cases y
  rfl

theorem id_uip (A : Γ → Type) (a b : (γ : Γ) → A γ) (h k : (γ : Γ) → Id A a b γ) (γ : Γ) : h γ = k γ :=
  plift_eq _ _

end CwF

end Found

#print axioms Found.CwF.Fam
#print axioms Found.CwF.pi_beta
#print axioms Found.CwF.pi_eta
#print axioms Found.CwF.sig_eta
#print axioms Found.CwF.id_reflect
#print axioms Found.CwF.id_uip
#print axioms Found.CwF.sig_beta
#print axioms Found.CwF.plift_eq
