/-
  T157. found/Institutions — Goguen–Burstall institutions as a point: a
  category of signatures, a sentence functor, a model functor and the
  satisfaction condition (truth is invariant under change of notation).
  * Abstract structure (signatures and morphisms as a parameter).
  * Instance: propositional logic — signatures = atom types, morphisms =
    renamings, sentences = formulas, models = Prop-valuations, reduct =
    precomposition; the satisfaction condition holds (by induction).
  Every logic point of the map with a signature notion is an institution;
  comorphisms are the translations (lines).

  Lean 4 core only, hand-written proofs, no axioms.
-/

namespace Found

namespace Inst

universe u v w

structure Institution where
  Sig : Type u
  Hom : Sig → Sig → Type v
  Sen : Sig → Type w
  Mod : Sig → Type w
  sen : {S₁ S₂ : Sig} → Hom S₁ S₂ → Sen S₁ → Sen S₂
  red : {S₁ S₂ : Sig} → Hom S₁ S₂ → Mod S₂ → Mod S₁
  sat : (S : Sig) → Mod S → Sen S → Prop
  condition : ∀ {S₁ S₂} (σ : Hom S₁ S₂) (M : Mod S₂) (φ : Sen S₁),
    sat S₂ M (sen σ φ) ↔ sat S₁ (red σ M) φ

inductive PF (A : Type) where
  | atom : A → PF A
  | bot : PF A
  | and : PF A → PF A → PF A
  | or : PF A → PF A → PF A
  | imp : PF A → PF A → PF A

def ren {A B : Type} (σ : A → B) : PF A → PF B
  | .atom a => .atom (σ a)
  | .bot => .bot
  | .and p q => .and (ren σ p) (ren σ q)
  | .or p q => .or (ren σ p) (ren σ q)
  | .imp p q => .imp (ren σ p) (ren σ q)

def sat {A : Type} (v : A → Prop) : PF A → Prop
  | .atom a => v a
  | .bot => False
  | .and p q => sat v p ∧ sat v q
  | .or p q => sat v p ∨ sat v q
  | .imp p q => sat v p → sat v q

theorem condition {A B : Type} (σ : A → B) (v : B → Prop) :
    (φ : PF A) → (sat v (ren σ φ) ↔ sat (fun a => v (σ a)) φ)
  | .atom _ => Iff.rfl
  | .bot => Iff.rfl
  | .and p q => ⟨fun h => ⟨(condition σ v p).mp h.1, (condition σ v q).mp h.2⟩,
                 fun h => ⟨(condition σ v p).mpr h.1, (condition σ v q).mpr h.2⟩⟩
  | .or p q => ⟨fun h => h.elim (fun a => Or.inl ((condition σ v p).mp a)) (fun b => Or.inr ((condition σ v q).mp b)),
                fun h => h.elim (fun a => Or.inl ((condition σ v p).mpr a)) (fun b => Or.inr ((condition σ v q).mpr b))⟩
  | .imp p q => ⟨fun h x => (condition σ v q).mp (h ((condition σ v p).mpr x)),
                 fun h x => (condition σ v q).mpr (h ((condition σ v p).mp x))⟩

def propInst : Institution.{1, 0, 1} where
  Sig := Type
  Hom A B := A → B
  Sen A := ULift (PF A)
  Mod A := ULift (A → Prop)
  sen σ φ := ⟨ren σ φ.down⟩
  red σ M := ⟨fun a => M.down (σ a)⟩
  sat _ M φ := sat M.down φ.down
  condition σ M φ := condition σ M.down φ.down

end Inst

end Found

#print axioms Found.Inst.condition
#print axioms Found.Inst.propInst
