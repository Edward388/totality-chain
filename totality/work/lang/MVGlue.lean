/-
  lang/MVGlue — SC_MAP step S4d (Poincaré duality by Mayer–Vietoris induction), first step: exactness of the
  Mayer–Vietoris sequence of simplicial cochains in the middle. A complex is a Boolean membership test on ordered
  simplices, closed under faces (Closed). For complexes A, B and cochains φ on A, ψ on B that agree on A ∩ B,
      glue A φ ψ σ = φ σ if σ ∈ A, ψ σ otherwise
  restricts to φ on A and to ψ on B (glue_left, glue_right), and if φ, ψ are cocycles on A, B then glue A φ ψ is a
  cocycle on A ∪ B (glue_cocycle): a pair of cocycles agreeing on the intersection comes from the union.
    Closed, CocOn, union, glue, glue_left, glue_right, cob_on, glue_cocycle
  Lean 4 core plus lang/SimpCob; proofs by hand, no axioms.
-/
import lang.SimpCob

namespace MVGlue

open DetChain LibSum SimpCob

/-- a complex is closed under taking faces. -/
def Closed (A : List Nat → Bool) : Prop := ∀ σ i, A σ = true → A (del σ i) = true

/-- the union of two complexes. -/
def union (A B : List Nat → Bool) : List Nat → Bool := fun σ => A σ || B σ

section
variable {R : Type} (K : CRing R)

/-- φ is an n-cocycle on A. -/
def CocOn (A : List Nat → Bool) (n : Nat) (φ : List Nat → R) : Prop := ∀ τ, A τ = true → cob K n φ τ = K.zero

/-- the glued cochain. -/
def glue (A : List Nat → Bool) (φ ψ : List Nat → R) : List Nat → R := fun σ => cond (A σ) (φ σ) (ψ σ)

theorem glue_left (A : List Nat → Bool) (φ ψ : List Nat → R) (σ : List Nat) (h : A σ = true) : glue A φ ψ σ = φ σ := by
  show cond (A σ) (φ σ) (ψ σ) = φ σ
  rw [h]
  rfl

theorem glue_right (A B : List Nat → Bool) (φ ψ : List Nat → R) (hag : ∀ σ, A σ = true → B σ = true → φ σ = ψ σ)
    (σ : List Nat) (h : B σ = true) : glue A φ ψ σ = ψ σ := by
  show cond (A σ) (φ σ) (ψ σ) = ψ σ
  cases hA : A σ with
  | true => exact hag σ hA h
  | false => rfl

/-- the coboundary at τ only sees the faces of τ. -/
theorem cob_on (n : Nat) (φ ψ : List Nat → R) (τ : List Nat) (h : ∀ i, φ (del τ i) = ψ (del τ i)) :
    cob K n φ τ = cob K n ψ τ :=
  sum_ext (toSemi K) _ _ (fun i => by
    show K.mul (sg K i) (φ (del τ i)) = K.mul (sg K i) (ψ (del τ i))
    rw [h i]) (rng (n + 1))

/-- **Mayer–Vietoris in the middle**: cocycles agreeing on A ∩ B glue to a cocycle on A ∪ B. -/
theorem glue_cocycle (A B : List Nat → Bool) (hA : Closed A) (hB : Closed B) (n : Nat) (φ ψ : List Nat → R)
    (hag : ∀ σ, A σ = true → B σ = true → φ σ = ψ σ) (hφ : CocOn K A n φ) (hψ : CocOn K B n ψ) :
    CocOn K (union A B) n (glue A φ ψ) := fun τ hτ => by
  cases hAt : A τ with
  | true =>
    rw [cob_on K n (glue A φ ψ) φ τ (fun i => glue_left A φ ψ _ (hA τ i hAt))]
    exact hφ τ hAt
  | false =>
    have hBt : B τ = true := by
      have h2 : (A τ || B τ) = true := hτ
      rw [hAt] at h2
      exact h2
    rw [cob_on K n (glue A φ ψ) ψ τ (fun i => glue_right A B φ ψ hag _ (hB τ i hBt))]
    exact hψ τ hBt

end

end MVGlue

#print axioms MVGlue.Closed
#print axioms MVGlue.union
#print axioms MVGlue.CocOn
#print axioms MVGlue.glue
#print axioms MVGlue.glue_left
#print axioms MVGlue.glue_right
#print axioms MVGlue.cob_on
#print axioms MVGlue.glue_cocycle
