/-
  T194 (classifying topos), part 10. found/Gt10 — renaming of variables in
  geometric formulas and its forcing lemma (forcing a renamed formula is
  forcing the formula at the composed valuation); iterated ∃; sheaf models
  of a geometric theory over arbitrary small sites, and semantic entailment
  (truth in every sheaf model at every stage).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt9

namespace Found

namespace Gt

open Sh

def upR (σ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => σ n + 1

def renG (σ : Nat → Nat) : GFm → GFm
  | .atom R l => .atom R (lmapG σ l)
  | .eq i j => .eq (σ i) (σ j)
  | .top => .top
  | .conj a b => .conj (renG σ a) (renG σ b)
  | .sup φ => .sup (fun n => renG σ (φ n))
  | .ex φ => .ex (renG (upR σ) φ)

def exN : Nat → GFm → GFm
  | 0, φ => φ
  | m + 1, φ => .ex (exN m φ)

section F

variable {C : ECat.{0, 0}} (J : GTop C) (M : @GStr C)

theorem force_eqval {c : C.Ob} {ρ ρ' : Nat → (M.P.obj c).car} (h : ∀ n, ρ n = ρ' n) (φ : GFm) :
    force J M c ρ φ → force J M c ρ' φ :=
  force_resp J M φ (fun n => by rw [h n]; exact (M.P.obj c).refl _)

theorem lmapG_lmapG {X Y Z : Type} (f : X → Y) (g : Y → Z) (l : List X) :
    lmapG g (lmapG f l) = lmapG (fun x => g (f x)) l := lmapG_comp f g l

theorem force_ren : (φ : GFm) → (σ : Nat → Nat) → ∀ {c : C.Ob} (ρ : Nat → (M.P.obj c).car),
    force J M c ρ (renG σ φ) ↔ force J M c (fun n => ρ (σ n)) φ
  | .atom R l, σ, c, ρ => by
    show M.rel R c (lmapG ρ (lmapG σ l)) ↔ M.rel R c (lmapG (fun n => ρ (σ n)) l)
    rw [lmapG_lmapG]
  | .eq _ _, _, _, _ => Iff.rfl
  | .top, _, _, _ => Iff.rfl
  | .conj a b, σ, _, ρ => ⟨fun ⟨x, y⟩ => ⟨(force_ren a σ ρ).1 x, (force_ren b σ ρ).1 y⟩,
      fun ⟨x, y⟩ => ⟨(force_ren a σ ρ).2 x, (force_ren b σ ρ).2 y⟩⟩
  | .sup φ, σ, _, ρ => ⟨fun ⟨S, hS, g⟩ => ⟨S, hS, fun d f hf => match g d f hf with
        | ⟨i, fi⟩ => ⟨i, (force_ren (φ i) σ _).1 fi⟩⟩,
      fun ⟨S, hS, g⟩ => ⟨S, hS, fun d f hf => match g d f hf with
        | ⟨i, fi⟩ => ⟨i, (force_ren (φ i) σ _).2 fi⟩⟩⟩
  | .ex φ, σ, _, ρ =>
    have e : ∀ {d : C.Ob} (ρ' : Nat → (M.P.obj d).car) (a : (M.P.obj d).car) n,
        extV M ρ' a (upR σ n) = extV M (fun k => ρ' (σ k)) a n := fun _ _ n => match n with
      | 0 => rfl
      | _ + 1 => rfl
    ⟨fun ⟨S, hS, g⟩ => ⟨S, hS, fun d f hf => match g d f hf with
        | ⟨a, fa⟩ => ⟨a, force_eqval J M (e _ a) φ ((force_ren φ (upR σ) _).1 fa)⟩⟩,
      fun ⟨S, hS, g⟩ => ⟨S, hS, fun d f hf => match g d f hf with
        | ⟨a, fa⟩ => ⟨a, (force_ren φ (upR σ) _).2 (force_eqval J M (fun n => (e _ a n).symm) φ fa)⟩⟩⟩

end F

/-- a sheaf model of a geometric theory over some small site -/
structure SModel (T : Seq → Prop) where
  D : ECat.{0, 0}
  K : GTop D
  M : @GStr D
  sheaf : IsSheaf K M.P
  closed : Closed K M
  model : IsModel K M T

/-- semantic entailment: φ ⊨_T ψ in every sheaf model at every stage -/
def Ent (T : Seq → Prop) (φ ψ : GFm) : Prop :=
  ∀ (N : SModel T) (c : N.D.Ob) (ρ : Nat → (N.M.P.obj c).car), force N.K N.M c ρ φ → force N.K N.M c ρ ψ

theorem ent_refl (T : Seq → Prop) (φ : GFm) : Ent T φ φ := fun _ _ _ h => h

theorem ent_trans {T : Seq → Prop} {φ ψ χ : GFm} (h1 : Ent T φ ψ) (h2 : Ent T ψ χ) : Ent T φ χ :=
  fun N c ρ h => h2 N c ρ (h1 N c ρ h)

theorem ent_ax {T : Seq → Prop} {σ : Seq} (h : T σ) : Ent T σ.lhs σ.rhs := fun N c ρ f => N.model σ h c ρ f

end Gt

end Found

#print axioms Found.Gt.force_ren
#print axioms Found.Gt.ent_trans
#print axioms Found.Gt.ent_ax
#print axioms Found.Gt.force_eqval
#print axioms Found.Gt.lmapG_lmapG
#print axioms Found.Gt.ent_refl
