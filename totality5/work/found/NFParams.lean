/-
  T106 (b), slice N3b. found/NFParams — the cardinal parameters of Holmes'
  model of NF (as in the con-nf formalization), stated inside the classical
  point:
  * strict cardinal order Smaller A B (an injection A → B and none back),
    transitive and irreflexive, with Cantor's theorem A < (A → Prop);
  * regular κ (small subsets are bounded), strong limit μ (power sets of
    proper initial segments stay below μ), and the parameter interface
    (Λ without a maximum, #Λ < κ, κ < μ, cofinality of μ at least κ).
  The existence of such parameters and the tangle construction on them are
  the next slices (N4, N5).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Cardinal
import found.NoSelfVerify

namespace Found

namespace NFP

open CP WO Card

def Smaller (A B : Type) : Prop := (∃ f : A → B, Inj f) ∧ ¬ ∃ g : B → A, Inj g

theorem smaller_irrefl (A : Type) : ¬ Smaller A A := fun ⟨_, h⟩ => h ⟨id, fun _ _ e => e⟩

theorem smaller_trans {A B C : Type} (h1 : Smaller A B) (h2 : Smaller B C) : Smaller A C :=
  match h1, h2 with
  | ⟨⟨f, hf⟩, _⟩, ⟨⟨g, hg⟩, hn⟩ => ⟨⟨fun a => g (f a), fun _ _ e => hf _ _ (hg _ _ e)⟩,
      fun ⟨k, hk⟩ => hn ⟨fun c => f (k c), fun _ _ e => hk _ _ (hf _ _ e)⟩⟩

/-- Cantor: every type is smaller than its power type -/
theorem cantor (A : Type) : Smaller A (A → Prop) :=
  ⟨⟨fun x y => y = x, fun x _ e => Eq.mp (congrArg (fun P : A → Prop => P x) e) rfl⟩,
   fun ⟨g, hg⟩ => NoSelfVerify.cantor_inj g hg⟩

variable (K : Classical')

/-- the proper initial segment below m -/
def Seg {μ : Type} (m : μ) : Type := {x : μ // Lt' K x m}

/-- κ is regular: every subset smaller than κ is bounded -/
def Regular (κ : Type) : Prop :=
  ∀ S : κ → Prop, Smaller {x // S x} κ → ∃ b : κ, ∀ x, S x → Lt' K x b

/-- μ is a strong limit: power sets of proper initial segments stay below μ -/
def StrongLimit (μ : Type) : Prop := ∀ m : μ, Smaller (Seg K m → Prop) μ

/-- cofinality of μ is at least κ: subsets of μ smaller than κ are bounded -/
def CofGe (μ κ : Type) : Prop := ∀ S : μ → Prop, Smaller {x // S x} κ → ∃ b : μ, ∀ x, S x → Lt' K x b

/-- the parameters of the construction -/
structure Params where
  Λ : Type
  κ : Type
  μ : Type
  noMax : ∀ i : Λ, ∃ j, Lt' K i j
  Λ_small : Smaller Λ κ
  κ_regular : Regular K κ
  κ_lt_μ : Smaller κ μ
  μ_strong : StrongLimit K μ
  μ_cof : CofGe K μ κ

end NFP

end Found

#print axioms Found.NFP.smaller_trans
#print axioms Found.NFP.cantor
#print axioms Found.NFP.smaller_irrefl
