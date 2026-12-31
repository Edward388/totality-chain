/-
  T194 (classifying topos), part 59. found/Gt59 — the key lemma for N_F,
  countable disjunctions: a generalized element on which ⋁ φ_n holds is
  covered (in J_T) by the image subobjects of the φ_n, and continuity of F
  brings the cover down to the stages.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt58

namespace Found

namespace Gt

open Sh

variable (T : Seq → Prop)

/-- the arrows into A along which some disjunct holds -/
def SupSv {A : SObj} (ρ : Nat → (SynCat T).Hom A U1) (k : Nat) (φs : Nat → GFm) : Sieve (SynCat T) A where
  S := fun {B} u => ∃ n, Sem T k B (fun i => (SynCat T).comp u (ρ i)) (φs n)
  resp := fun {_} {_ _} e ⟨n, s⟩ => ⟨n, sem_heq T (fun i _ => (SynCat T).comp_resp e ((SynCat T).hrefl (ρ i))) s⟩
  stable := fun {_ _} {u} ⟨n, s⟩ g => ⟨n, sem_heq T (fun i _ => (SynCat T).hsymm ((SynCat T).assoc g u (ρ i)))
    (sem_pre T g _ s)⟩

theorem sup_hit_cov {A : SObj} (ρ : Nat → (SynCat T).Hom A U1) (k : Nat) (φs : Nat → GFm) (hφs : ∀ n, FVg k (φs n))
    (h : Sem T k A ρ (.sup φs)) :
    ∀ (N : SModel T) c (σ : Nat → (N.M.P.obj c).car), force N.K N.M c σ A.φ →
      N.K.cov (hitF T N (imgFam T ρ k φs hφs) σ) := by
  intro N c σ hφ
  refine N.K.trans (cov_tot T N ρ σ hφ k) (fun d g ⟨w, hw⟩ => ?_)
  match h N d (resV N.M g σ) w (force_stable N.K N.M A.φ g σ hφ) hw with
  | ⟨S', hS', hh'⟩ =>
  refine cov_mono N.K hS' (fun e hk hk' => ?_)
  match hh' e hk hk' with
  | ⟨n, hn⟩ =>
  have hB := img_hit T N k (φs n) (hφs n) ρ g hk σ hφ w hw hn
  exact ⟨n, resV N.M (N.D.comp hk g) σ, witL N.M (resV N.M (N.D.comp hk g) σ) A.n, len_witL N.M _ A.n,
    witL_agree N.M _ A.n, id_hits T N (subO A (imgF T ρ k (φs n)) (fv_imgF T ρ k (φs n) (hφs n))) _ hB⟩

theorem supSv_cov (Kc : CP.Classical') {A : SObj} (ρ : Nat → (SynCat T).Hom A U1) (k : Nat) (φs : Nat → GFm)
    (hφs : ∀ n, FVg k (φs n)) (h : Sem T k A ρ (.sup φs)) : (JTc T Kc).cov (SupSv T ρ k φs) :=
  ⟨imgFam T ρ k φs hφs, fun n => ⟨n, sem_img T k (φs n) (hφs n) A ρ⟩, sup_hit_cov T ρ k φs hφs h⟩

variable {D : ECat.{0, 0}} (K : GTop D) (F : EFun (SynCat T) (ShCat K))

theorem kl_sup (Kc : CP.Classical') (hC : ContF (JTc T Kc) K F) (k : Nat) (φs : Nat → GFm)
    (hφs : ∀ n, FVg k (φs n)) (IH : ∀ n, KLst T K F (φs n) k) : KLst T K F (.sup φs) k := by
  intro c v E ρ e r
  let C := SynCat T
  constructor
  · intro ⟨S, hS, hh⟩
    refine K.trans hS (fun d f hf => ?_)
    match hh d f hf with
    | ⟨n, hn⟩ =>
    exact cov_mono K ((IH n d _ E ρ _ (rep_res T K F f r)).1 hn) (fun _ g ⟨E', w, e', h1, s⟩ =>
      ⟨E', w, e', ((F.obj E).1.obj _).trans h1 (((F.obj E).1.obj _).symm ((F.obj E).1.map_comp g f e)),
        sem_sup T n s⟩)
  · intro h
    refine force_local K (NFStr T K F) (nf_closed T K F) _ v _ h (fun d g ⟨E', w, e', h1, s⟩ => ?_)
    refine ⟨HitS K F (SupSv T (fun i => C.comp w (ρ i)) k φs) e',
      hC E' _ (supSv_cov T Kc _ k φs hφs s) d e', fun d' g' ⟨B, u, ⟨n, sn⟩, y, hy⟩ => ⟨n, ?_⟩⟩
    have fac : ((F.obj E).1.obj d').eqv ((F.map (C.comp u w)).app d' y) ((F.obj E).1.map (D.comp g' g) e) :=
      fac_comp T K F w u g g' h1 hy
    have mem : (FacS T K F k (φs n) ρ ((F.obj E).1.map (D.comp g' g) e)).S (D.id d') :=
      ⟨B, C.comp u w, y, ((F.obj E).1.obj d').trans fac (((F.obj E).1.obj d').symm ((F.obj E).1.map_id d' _)),
        sem_heq T (fun i _ => C.hsymm (C.assoc u w (ρ i))) sn⟩
    have hcov : K.cov (FacS T K F k (φs n) ρ ((F.obj E).1.map (D.comp g' g) e)) :=
      cov_mono K (K.top d') (fun _ h' _ => (FacS T K F k (φs n) ρ _).resp (D.comp_id h')
        ((FacS T K F k (φs n) ρ _).stable mem h'))
    have f1 := (IH n d' _ E ρ _ (rep_res T K F (D.comp g' g) r)).2 hcov
    exact force_resp K (NFStr T K F) (φs n) (fun i => ((F.obj U1).1.obj d').symm (res_comp (NFStr T K F) g g' v i)) f1

end Gt

end Found

#print axioms Found.Gt.SupSv
#print axioms Found.Gt.supSv_cov
#print axioms Found.Gt.kl_sup
#print axioms Found.Gt.sup_hit_cov
