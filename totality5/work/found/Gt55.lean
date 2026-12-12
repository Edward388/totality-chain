/-
  T194 (classifying topos), part 55. found/Gt55 — the structure N_F of a
  functor F : C_T → Sh(D, K): carrier F(U1); R holds of a list vs at c
  when, locally, vs is the image of one generalized element e ∈ F(E)
  under arrows ρ_i : E → U1 with Sem(E ⊢ R(ρ)). It is closed (separated,
  local relations).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt54

namespace Found

namespace Gt

open Sh

variable (T : Seq → Prop) {D : ECat.{0, 0}} (K : GTop D) (F : EFun (SynCat T) (ShCat K))

/-- the images of e under ρ_{m-1}, …, ρ_0 -/
def elsL {E : SObj} (ρ : Nat → (SynCat T).Hom E U1) (m : Nat) {d : D.Ob} (e : ((F.obj E).1.obj d).car) :
    List (((F.obj U1).1.obj d).car) :=
  lmapG (fun i => (F.map (ρ i)).app d e) (rangeG m)

theorem els_nat {E : SObj} (ρ : Nat → (SynCat T).Hom E U1) {d d' : D.Ob} (h : D.Hom d' d)
    (e : ((F.obj E).1.obj d).car) : (l : List Nat) →
    LEq (F.obj U1).1 d' (lmapG (fun i => (F.map (ρ i)).app d' ((F.obj E).1.map h e)) l)
      (lmapG ((F.obj U1).1.map h) (lmapG (fun i => (F.map (ρ i)).app d e) l))
  | [] => trivial
  | i :: l => ⟨(F.map (ρ i)).nat h e, els_nat ρ h e l⟩

def RelS (R : Nat) {c : D.Ob} (vs : List (((F.obj U1).1.obj c).car)) : Sieve D c where
  S := fun {d} g => ∃ (m : Nat) (E : SObj) (ρ : Nat → (SynCat T).Hom E U1) (e : ((F.obj E).1.obj d).car),
    m = lenG vs ∧ LEq (F.obj U1).1 d (elsL T K F ρ m e) (lmapG ((F.obj U1).1.map g) vs) ∧
    Sem T m E ρ (.atom R (rangeG m))
  resp := fun h ⟨m, E, ρ, e, hm, h1, hs⟩ => ⟨m, E, ρ, e, hm, leq_trans _ _ _ _ h1 (leq_resp _ h vs), hs⟩
  stable := fun {_ _} {g} ⟨m, E, ρ, e, hm, h1, hs⟩ h => ⟨m, E, ρ, (F.obj E).1.map h e, hm,
    leq_trans _ _ _ _ (els_nat T K F ρ h e _) (leq_trans _ _ _ _ (leq_lmap _ h _ _ h1) (leq_comp _ g h vs)), hs⟩

def relF (R : Nat) (c : D.Ob) (vs : List (((F.obj U1).1.obj c).car)) : Prop := K.cov (RelS T K F R vs)

/-- the structure N_F -/
def NFStr : @GStr D where
  P := (F.obj U1).1
  rel := relF T K F
  rel_resp := fun _ _ l l' hl h => cov_mono K h (fun _ g ⟨m, E, ρ, x, hm, h1, hs⟩ =>
    ⟨m, E, ρ, x, hm.trans (leq_len _ l l' hl), leq_trans _ _ _ _ h1 (leq_lmap _ g l l' hl), hs⟩)
  rel_stable := fun _ {_ _} f l h => cov_mono K (K.pull f h) (fun _ g ⟨m, E, ρ, x, hm, h1, hs⟩ =>
    ⟨m, E, ρ, x, hm.trans (len_lmapG _ l).symm, leq_trans _ _ _ _ h1 (leq_symm _ _ _ (leq_comp _ f g l)), hs⟩)

theorem nf_closed : Closed K (NFStr T K F) where
  sep := sheaf_sep K _ (F.obj U1).2
  rel_loc := fun _ _ l _ hS h => K.trans hS (fun _ f hf => cov_mono K (h _ f hf) (fun _ g ⟨m, E, ρ, x, hm, h1, hs⟩ =>
    ⟨m, E, ρ, x, hm.trans (len_lmapG _ l), leq_trans _ _ _ _ h1 (leq_comp _ f g l), hs⟩))

end Gt

end Found

#print axioms Found.Gt.RelS
#print axioms Found.Gt.els_nat
#print axioms Found.Gt.NFStr
#print axioms Found.Gt.nf_closed
