/-
  T194 (classifying topos), part 22. found/Gt22 — the coverage of the
  syntactic site: a sieve S on A covers when, in every sheaf model, every
  element ρ of A has, locally, an arrow u ∈ S and a source value σ with
  u(σ, ρ). The stages where this happens form a sieve; the maximal sieve
  covers (by the identity arrow).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt21

namespace Found

namespace Gt

open Sh

variable (T : Seq → Prop)

/-- the stages where some arrow of S hits ρ -/
def hitS (N : SModel T) {A : SObj} (S : Sieve (SynCat T) A) {c : N.D.Ob} (ρ : Nat → (N.M.P.obj c).car) :
    Sieve N.D c where
  S := fun {d} g => ∃ (B : SObj) (u : (SynCat T).Hom B A), S.S u ∧ ∃ (σ : Nat → (N.M.P.obj d).car) (ys : List (N.M.P.obj d).car),
    lenG ys = A.n ∧ (∀ i, i < A.n → (N.M.P.obj d).eqv (extLV N.M σ ys i) (resV N.M g ρ i)) ∧
    force N.K N.M d (extLV N.M σ ys) u.1
  resp := fun e ⟨B, u, hu, σ, ys, hl, he, hf⟩ => ⟨B, u, hu, σ, ys, hl,
    fun i hi => (N.M.P.obj _).trans (he i hi) (N.M.P.map_resp (ρ i) e), hf⟩
  stable := fun {_ _} {g} ⟨B, u, hu, σ, ys, hl, he, hf⟩ k => ⟨B, u, hu, resV N.M k σ, lmapG (N.M.P.map k) ys,
    (len_lmapG _ ys).trans hl,
    fun i hi => (N.M.P.obj _).trans ((N.M.P.obj _).symm (res_block N.M k σ ys i))
      ((N.M.P.obj _).trans (N.M.P.map_eqv k (he i hi)) (res_comp N.M g k ρ i)),
    force_resp N.K N.M u.1 (res_block N.M k σ ys) (force_stable N.K N.M u.1 k _ hf)⟩

def CovT {A : SObj} (S : Sieve (SynCat T) A) : Prop :=
  ∀ (N : SModel T) c (ρ : Nat → (N.M.P.obj c).car), force N.K N.M c ρ A.φ → N.K.cov (hitS T N S ρ)

theorem covT_resp {A : SObj} {S S' : Sieve (SynCat T) A} (h : SEq S S') (hS : CovT T S) : CovT T S' :=
  fun N c ρ hφ => cov_mono N.K (hS N c ρ hφ) (fun _ _ ⟨B, u, hu, rest⟩ => ⟨B, u, (h B u).1 hu, rest⟩)

/-- the identity arrow hits every element -/
theorem id_hits (N : SModel T) (A : SObj) {d : N.D.Ob} (ρ : Nat → (N.M.P.obj d).car) (hφ : force N.K N.M d ρ A.φ) :
    force N.K N.M d (extLV N.M ρ (witL N.M ρ A.n)) (idF A) := by
  have hwl := len_witL N.M ρ A.n
  refine ⟨(force_ren N.K N.M A.φ _ _).2 (force_eqval N.K N.M
    (fun i => (shift_val N.M ρ _ A.n hwl i).symm) A.φ hφ), (force_eqBlock N.K N.M A.n _).2 (fun i hi => ?_)⟩
  rw [witL_val N.M ρ A.n ρ i hi, shift_val N.M ρ _ A.n hwl i]
  exact (N.M.P.obj d).refl _

theorem covT_top (A : SObj) : CovT T (maxS A) := fun N c ρ hφ =>
  cov_mono N.K (N.K.top c) (fun d g _ => ⟨A, (SynCat T).id A, trivial, resV N.M g ρ, witL N.M (resV N.M g ρ) A.n,
    len_witL N.M _ A.n, fun i hi => by rw [witL_val N.M _ A.n _ i hi]; exact (N.M.P.obj d).refl _,
    id_hits T N A (resV N.M g ρ) (force_stable N.K N.M A.φ g ρ hφ)⟩)

end Gt

end Found

#print axioms Found.Gt.hitS
#print axioms Found.Gt.covT_resp
#print axioms Found.Gt.covT_top
#print axioms Found.Gt.id_hits
