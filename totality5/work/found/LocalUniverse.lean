/-
  T155. found/LocalUniverse — local universes (Lumsdaine–Warren) as a
  point: the coherence problem of type-theoretic models is solved by
  representing a type in context Γ as a map Γ → U into a universe
  (U, El) — a value of the universe coordinate — so substitution is
  precomposition and is strictly functorial.
  * types Γ ⊢ A := Γ → U; terms := sections of El ∘ A; substitution by
    precomposition; strict laws A[id] = A, A[σ][τ] = A[σ∘τ] (rfl).
  * comprehension Γ.A := Σ γ, El (A γ) with projection and pairing; the
    substitution of a pair is the pair of substitutions (rfl).
  Type-theoretic model toposes (Shulman) are cited.

  Lean 4 core only, hand-written proofs, no axioms.
-/

namespace Found

namespace LU

universe u v

structure Univ where
  U : Type u
  El : U → Type u

variable (W : Univ.{u})

def Ty (Γ : Type u) : Type u := Γ → W.U
def Tm (Γ : Type u) (A : Ty W Γ) : Type u := (γ : Γ) → W.El (A γ)

def subTy {Δ Γ : Type u} (A : Ty W Γ) (σ : Δ → Γ) : Ty W Δ := fun δ => A (σ δ)
def subTm {Δ Γ : Type u} {A : Ty W Γ} (a : Tm W Γ A) (σ : Δ → Γ) : Tm W Δ (subTy W A σ) := fun δ => a (σ δ)

theorem sub_id {Γ : Type u} (A : Ty W Γ) : subTy W A (fun γ => γ) = A := rfl
theorem sub_comp {Θ Δ Γ : Type u} (A : Ty W Γ) (σ : Δ → Γ) (τ : Θ → Δ) :
    subTy W (subTy W A σ) τ = subTy W A (fun θ => σ (τ θ)) := rfl
theorem subTm_comp {Θ Δ Γ : Type u} {A : Ty W Γ} (a : Tm W Γ A) (σ : Δ → Γ) (τ : Θ → Δ) :
    subTm W (subTm W a σ) τ = subTm W a (fun θ => σ (τ θ)) := rfl

def ext (Γ : Type u) (A : Ty W Γ) : Type u := (γ : Γ) × W.El (A γ)
def p {Γ : Type u} {A : Ty W Γ} : ext W Γ A → Γ := fun x => x.1
def q {Γ : Type u} {A : Ty W Γ} : Tm W (ext W Γ A) (subTy W A (p W)) := fun x => x.2
def pair {Δ Γ : Type u} {A : Ty W Γ} (σ : Δ → Γ) (a : Tm W Δ (subTy W A σ)) : Δ → ext W Γ A :=
  fun δ => ⟨σ δ, a δ⟩

theorem p_pair {Δ Γ : Type u} {A : Ty W Γ} (σ : Δ → Γ) (a : Tm W Δ (subTy W A σ)) :
    (fun δ => p W (pair W σ a δ)) = σ := rfl
theorem q_pair {Δ Γ : Type u} {A : Ty W Γ} (σ : Δ → Γ) (a : Tm W Δ (subTy W A σ)) :
    subTm W (q W) (pair W σ a) = a := rfl
theorem pair_sub {Θ Δ Γ : Type u} {A : Ty W Γ} (σ : Δ → Γ) (a : Tm W Δ (subTy W A σ)) (τ : Θ → Δ) :
    (fun θ => pair W σ a (τ θ)) = pair W (fun θ => σ (τ θ)) (subTm W a τ) := rfl

end LU

end Found

#print axioms Found.LU.sub_id
#print axioms Found.LU.sub_comp
#print axioms Found.LU.subTm_comp
#print axioms Found.LU.p_pair
#print axioms Found.LU.q_pair
#print axioms Found.LU.pair_sub
