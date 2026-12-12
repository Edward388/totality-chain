/-
  T194 (classifying topos), part 61. found/Gt61 — a flat continuous functor
  F : C_T → Sh(D, K) gives a sheaf model N_F of T (for T in finite
  contexts): a sequent's left side, read through a local representation
  and the key lemma, factors through generalized elements on which the
  right side holds. N_F is inhabited.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt60

namespace Found

namespace Gt

open Sh

variable (T : Seq → Prop) {D : ECat.{0, 0}} (K : GTop D) (F : EFun (SynCat T) (ShCat K))

theorem nf_valid (Kc : CP.Classical') (hF : FlatF K F) (hC : ContF (JTc T Kc) K F) {k : Nat} {φ ψ : GFm}
    (hφ : FVg k φ) (hψ : FVg k ψ) (h : Ent T φ ψ) (c : D.Ob) (v : Nat → ((F.obj U1).1.obj c).car)
    (f : force K (NFStr T K F) c v φ) : force K (NFStr T K F) c v ψ :=
  force_local K (NFStr T K F) (nf_closed T K F) ψ v _
    (rep_ex T K F hF (inhU_cov T K F Kc hF hC) k c v) (fun d g ⟨E, ρ, e, r⟩ =>
      (key_lemma T K F Kc hF hC ψ k hψ d _ E ρ e r).2
        (cov_mono K ((key_lemma T K F Kc hF hC φ k hφ d _ E ρ e r).1 (force_stable K (NFStr T K F) φ g v f))
          (fun _ _ ⟨E', w, e', h1, s⟩ => ⟨E', w, e', h1, sem_ent T h s⟩)))

/-- the model of a flat continuous functor -/
def NFModel (Kc : CP.Classical') (hF : FlatF K F) (hC : ContF (JTc T Kc) K F)
    (hT : ∀ σ, T σ → ∃ k, FVg k σ.lhs ∧ FVg k σ.rhs) : SModel T where
  D := D
  K := K
  M := NFStr T K F
  sheaf := (F.obj U1).2
  closed := nf_closed T K F
  model := fun σ hσ c v f => match hT σ hσ with
    | ⟨_, hl, hr⟩ => nf_valid T K F Kc hF hC hl hr (ent_ax hσ) c v f

theorem nf_inh (Kc : CP.Classical') (hF : FlatF K F) (hC : ContF (JTc T Kc) K F)
    (hT : ∀ σ, T σ → ∃ k, FVg k σ.lhs ∧ FVg k σ.rhs) : Inh (NFModel T K F Kc hF hC hT) :=
  fun c => inhU_cov T K F Kc hF hC c

end Gt

end Found

#print axioms Found.Gt.nf_valid
#print axioms Found.Gt.NFModel
#print axioms Found.Gt.nf_inh
