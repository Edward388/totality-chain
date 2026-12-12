/-
  T210 slice L4a. found/Schanuel — the line nominal sets ↔ Schanuel topos.
  A nominal set X gives the support functor on finite sets of atoms
  (lists S, inclusions):  X_S := {x | S supports x}.
  * Monotone: S ⊆ T ⇒ X_S ⊆ X_T (functorial on inclusions).
  * Covering: X nominal ⟺ every x lies in some X_S (X = colim X_S).
  * Equivariance: if S supports x then π[S] supports π·x (action on the
    functor along the injection π) — given the action respects composition.
  (The sheaf condition for the atomic topology and the converse functor →
  nominal set are the next slices.)

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Nominal

namespace Found

namespace Nom

def Sub' (S T : List Nat) : Prop := ∀ a, a ∈ S → a ∈ T

def XS (N : NSet) (S : List Nat) : N.X → Prop := Supports N S

theorem XS_mono (N : NSet) {S T : List Nat} (h : Sub' S T) (x : N.X) : XS N S x → XS N T x :=
  fun hs π hT => hs π (fun a m => hT a (h a m))

theorem nominal_iff_cover (N : NSet) : Nominal N ↔ ∀ x, ∃ S, XS N S x := Iff.rfl

/-- composition and inverse of permutations -/
def comp (π σ : Perm) : Perm := ⟨fun a => π.f (σ.f a), fun a => σ.g (π.g a),
  fun a => (congrArg π.f (σ.fg (π.g a))).trans (π.fg a),
  fun a => (congrArg σ.g (π.gf (σ.f a))).trans (σ.gf a)⟩

def inv (π : Perm) : Perm := ⟨π.g, π.f, π.gf, π.fg⟩

/-- an action respecting composition -/
def ActComp (N : NSet) : Prop := ∀ π σ x, N.act (comp π σ) x = N.act π (N.act σ x)

def image (π : Perm) : List Nat → List Nat
  | [] => []
  | a :: S => π.f a :: image π S

theorem mem_image (π : Perm) {a : Nat} : (S : List Nat) → a ∈ S → π.f a ∈ image π S
  | [], h => nomatch h
  | b :: S, h => by
    cases h with
    | head => exact .head _
    | tail _ h' => exact .tail _ (mem_image π S h')

/-- equivariance: π[S] supports π·x when S supports x -/
theorem equivariant (N : NSet) (hc : ActComp N) (π : Perm) (S : List Nat) (x : N.X) (hs : XS N S x) :
    XS N (image π S) (N.act π x) := by
  intro σ hσ
  -- σ fixes π[S], so π⁻¹ σ π fixes S
  have hfix : Fixes (comp (inv π) (comp σ π)) S := fun a m => by
    show π.g (σ.f (π.f a)) = a
    rw [hσ (π.f a) (mem_image π S m)]
    exact π.gf a
  have h1 : N.act (comp (inv π) (comp σ π)) x = x := hs _ hfix
  have h2 : N.act σ (N.act π x) = N.act π (N.act (comp (inv π) (comp σ π)) x) := by
    rw [← hc π, ← hc σ π]
    exact N.resp _ _ (fun a => by
      show σ.f (π.f a) = π.f (π.g (σ.f (π.f a)))
      rw [π.fg]) x
  rw [h2, h1]

end Nom

end Found

#print axioms Found.Nom.XS_mono
#print axioms Found.Nom.nominal_iff_cover
#print axioms Found.Nom.mem_image
#print axioms Found.Nom.equivariant
