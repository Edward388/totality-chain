/-
  T194 (classifying topos), part 7. found/Gt7 — local character of
  forcing in sheaf structures: if the carrier is a sheaf (separated
  suffices) and the relations are J-closed, then a formula forced on a
  covering sieve is forced. Geometric theories (sequents φ ⊢ ψ) and their
  models in sheaves: every sequent is forced at every stage.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt6

namespace Found

namespace Gt

open Sh

variable {C : ECat.{0, 0}} (J : GTop C) (M : @GStr C)

/-- J-closed relations and a separated carrier -/
structure Closed : Prop where
  sep : Separated J M.P
  rel_loc : ∀ R c (l : List (M.P.obj c).car) (S : Sieve C c), J.cov S →
    (∀ d (f : C.Hom d c), S.S f → M.rel R d (lmapG (M.P.map f) l)) → M.rel R c l

/-- the sieve of stages where some disjunct is forced -/
def supS {c : C.Ob} (ρ : Nat → (M.P.obj c).car) (φ : Nat → GFm) : Sieve C c where
  S := fun g => ∃ i, force J M _ (resV M g ρ) (φ i)
  resp := fun e ⟨i, fi⟩ => ⟨i, force_resp J M (φ i) (fun n => M.P.map_resp (ρ n) e) fi⟩
  stable := fun ⟨i, fi⟩ k => ⟨i, force_resp J M (φ i) (res_comp M _ k ρ) (force_stable J M (φ i) k _ fi)⟩

/-- the sieve of stages with a witness -/
def exS {c : C.Ob} (ρ : Nat → (M.P.obj c).car) (φ : GFm) : Sieve C c where
  S := fun g => ∃ a, force J M _ (extV M (resV M g ρ) a) φ
  resp := fun e ⟨a, fa⟩ => ⟨a, force_resp J M φ (extV_eqv M (fun n => M.P.map_resp (ρ n) e) a) fa⟩
  stable := fun {_ _} {g} ⟨a, fa⟩ k => ⟨M.P.map k a, force_resp J M φ
      (ρ := resV M k (extV M (resV M g ρ) a)) (ρ' := extV M (resV M (C.comp k g) ρ) (M.P.map k a))
      (fun n => match n with
      | 0 => (M.P.obj _).refl _
      | n + 1 => res_comp M g k ρ n) (force_stable J M φ k _ fa)⟩

/-- local character -/
theorem force_local (hc : Closed J M) : (φ : GFm) → ∀ {c : C.Ob} (ρ : Nat → (M.P.obj c).car) (S : Sieve C c),
    J.cov S → (∀ d (f : C.Hom d c), S.S f → force J M d (resV M f ρ) φ) → force J M c ρ φ
  | .atom R l, c, ρ, S, hS, h => hc.rel_loc R c _ S hS (fun d f hf => by
      have := h d f hf
      show M.rel R d (lmapG (M.P.map f) (lmapG ρ l))
      rw [lmapG_comp]
      exact this)
  | .eq i j, _, ρ, S, hS, h => hc.sep _ S hS (ρ i) (ρ j) (fun d f hf => h d f hf)
  | .top, _, _, _, _, _ => trivial
  | .conj a b, c, ρ, S, hS, h => ⟨force_local hc a ρ S hS (fun d f hf => (h d f hf).1),
      force_local hc b ρ S hS (fun d f hf => (h d f hf).2)⟩
  | .sup φ, _, ρ, S, hS, h => ⟨supS J M ρ φ, J.trans hS (fun d f hf => match h d f hf with
      | ⟨T, hT, g⟩ => cov_mono J hT (fun e k hk => match g e k hk with
        | ⟨i, fi⟩ => ⟨i, force_resp J M (φ i) (res_comp M f k ρ) fi⟩)), fun _ _ hg => hg⟩
  | .ex φ, _, ρ, S, hS, h => ⟨exS J M ρ φ, J.trans hS (fun d f hf => match h d f hf with
      | ⟨T, hT, g⟩ => cov_mono J hT (fun e k hk => match g e k hk with
        | ⟨a, fa⟩ => ⟨a, force_resp J M φ (extV_eqv M (res_comp M f k ρ) a) fa⟩)), fun _ _ hg => hg⟩

/-- a geometric sequent φ ⊢ ψ (both in the same variables) -/
structure Seq where
  lhs : GFm
  rhs : GFm

/-- a model of a geometric theory in presheaves on the site -/
def IsModel (T : Seq → Prop) : Prop := ∀ σ, T σ → ∀ c (ρ : Nat → (M.P.obj c).car), force J M c ρ σ.lhs → force J M c ρ σ.rhs

end Gt

end Found

#print axioms Found.Gt.supS
#print axioms Found.Gt.exS
#print axioms Found.Gt.force_local
