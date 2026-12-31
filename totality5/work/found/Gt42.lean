/-
  T194 (classifying topos), part 42. found/Gt42 — the truth lemma for
  countable disjunctions: forcing ⋁_n φ_n in the universal model is Sem.
  The covering family for ⇐ is the family of image subobjects
  A.φ ∧ ∃v̄ (graph ∧ φ_n).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt41

namespace Found

namespace Gt

open Sh

variable (T : Seq → Prop)

theorem sem_pull (N : SModel T) {A B : SObj} (u : (SynCat T).Hom B A) (ρ : Nat → (SynCat T).Hom A U1) (k : Nat)
    {d : N.D.Ob} (σ' τ : Nat → (N.M.P.obj d).car) (ys : List (N.M.P.obj d).car) (hyl : lenG ys = A.n)
    (hu : force N.K N.M d (extLV N.M σ' ys) u.1) (he : ∀ i, i < A.n → (N.M.P.obj d).eqv (extLV N.M σ' ys i) (τ i))
    (w : Nat → (N.M.P.obj d).car) (hw : ∀ i, i < k → force N.K N.M d (extV N.M τ (w i)) (ρ i).1) :
    ∀ i, i < k → force N.K N.M d (extV N.M σ' (w i)) ((SynCat T).comp u (ρ i)).1 := fun i hi =>
  comp_intro T (Y := A) (Z := U1) (ρ i).2.1 N σ' ys [w i] hyl rfl hu
    (force_agree N.K N.M _ (1 + A.n) (ρ i).2.1 (ext_agree1 N.M A.n (fun j hj => (N.M.P.obj d).symm (he j hj)) (w i))
      (hw i hi))

theorem sem_res (N : SModel T) {A : SObj} (ρ : Nat → (SynCat T).Hom A U1) (k : Nat) {c d : N.D.Ob}
    (g : N.D.Hom d c) (σ v : Nat → (N.M.P.obj c).car) (hv : ∀ i, i < k → force N.K N.M c (extV N.M σ (v i)) (ρ i).1) :
    ∀ i, i < k → force N.K N.M d (extV N.M (resV N.M g σ) (resV N.M g v i)) (ρ i).1 := fun i hi =>
  force_resp N.K N.M _ (ext_res N.M g σ (v i)) (force_stable N.K N.M _ g _ (hv i hi))

variable (K : CP.Classical')

theorem tl_sup_l (k : Nat) (φs : Nat → GFm)
    (IH : ∀ n (B : SObj) (ρ' : Nat → (SynCat T).Hom B U1),
      force (JTc T K) (UStr T) B ρ' (φs n) ↔ Sem T k B ρ' (φs n))
    (A : SObj) (ρ : Nat → (SynCat T).Hom A U1) (h : force (JTc T K) (UStr T) A ρ (.sup φs)) :
    Sem T k A ρ (.sup φs) := by
  intro N c σ v hφ hv
  match h with
  | ⟨S, ⟨F, hF, hcov⟩, hh⟩ =>
  refine force_local N.K N.M N.closed _ v _ (hcov N c σ hφ) (fun d g ⟨n', σ', ys, hyl, he, hf⟩ => ?_)
  match hh _ (F.u n') (hF n') with
  | ⟨i, hi⟩ =>
  have r := (IH i _ _).1 hi N d σ' (resV N.M g v) ((F.u n').2.2.1 N d σ' ys hyl hf).1
    (sem_pull T N (F.u n') ρ k σ' (resV N.M g σ) ys hyl hf he _ (sem_res T N ρ k g σ v hv))
  exact ⟨maxS d, N.K.top d, fun _ h _ => ⟨i, force_stable N.K N.M _ h _ r⟩⟩

/-- the family of image subobjects -/
def imgFam {A : SObj} (ρ : Nat → (SynCat T).Hom A U1) (k : Nat) (φs : Nat → GFm) (hφs : ∀ n, FVg k (φs n)) :
    CFam T A :=
  ⟨fun n => subO A (imgF T ρ k (φs n)) (fv_imgF T ρ k (φs n) (hφs n)),
   fun n => inclH T A _ _ (imgF_sub T ρ k (φs n))⟩

/-- the k elements, restricted to an image subobject, satisfy φ -/
theorem sem_img (k : Nat) (ψ : GFm) (hψ : FVg k ψ) (A : SObj) (ρ : Nat → (SynCat T).Hom A U1) :
    Sem T k (subO A (imgF T ρ k ψ) (fv_imgF T ρ k ψ hψ))
      (fun i => (SynCat T).comp (inclH T A _ _ (imgF_sub T ρ k ψ)) (ρ i)) ψ := by
  intro N c σ v hB hv
  have hv' : ∀ i, i < k → force N.K N.M c (extV N.M σ (v i)) (ρ i).1 := fun i hi =>
    ((comp_incl T A _ _ (imgF_sub T ρ k ψ) (ρ i) N σ (v i)).1 (hv i hi)).2
  refine force_local N.K N.M N.closed ψ v _ (exN_wit N.K N.M _ k σ hB.2) (fun d g ⟨ws, hwl, ⟨hg, hp⟩⟩ => ?_)
  let W := extLV N.M (resV N.M g σ) ws
  have gr := (force_grK T N.K N.M ρ k W).1 hg
  refine force_agree N.K N.M ψ k hψ (fun i hi => ?_) hp
  have fi : force N.K N.M d (extV N.M (resV N.M g σ) (W i)) (ρ i).1 :=
    force_eqval N.K N.M (ρ := extV N.M (fun j => W (j + k)) (W i)) (ρ' := extV N.M (resV N.M g σ) (W i)) (fun m => match m with
      | 0 => rfl
      | j + 1 => shift_val N.M (resV N.M g σ) ws k hwl j) _ (gr i hi)
  exact (ρ i).2.2.2.2 N d (resV N.M g σ) [W i] [resV N.M g v i] rfl rfl fi (sem_res T N ρ k g σ v hv' i hi) 0
    (Nat.zero_lt_one)

/-- the image subobject of ψ contains every stage where values satisfy ψ -/
theorem img_hit (N : SModel T) (k : Nat) (ψ : GFm) (hψ : FVg k ψ) {A : SObj} (ρ : Nat → (SynCat T).Hom A U1)
    {c d e : N.D.Ob} (g : N.D.Hom d c) (h : N.D.Hom e d) (σ : Nat → (N.M.P.obj c).car) (hφ : force N.K N.M c σ A.φ)
    (w : Nat → (N.M.P.obj d).car) (hw : ∀ i, i < k → force N.K N.M d (extV N.M (resV N.M g σ) (w i)) (ρ i).1)
    (hn : force N.K N.M e (resV N.M h w) ψ) :
    force N.K N.M e (resV N.M (N.D.comp h g) σ) (imgF T ρ k ψ) := by
  let σ'' := resV N.M (N.D.comp h g) σ
  have hwl := len_witL N.M (resV N.M h w) k
  let W := extLV N.M σ'' (witL N.M (resV N.M h w) k)
  refine ⟨force_stable N.K N.M A.φ _ σ hφ, exN_of N.K N.M _ k σ'' _ hwl ⟨(force_grK T N.K N.M ρ k W).2 (fun i hi => ?_), ?_⟩⟩
  · have f1 := force_resp N.K N.M _ (ext_resR T N g h σ (w i)) (force_stable N.K N.M _ h _ (hw i hi))
    exact force_eqval N.K N.M (ρ := extV N.M σ'' (N.M.P.map h (w i))) (ρ' := extV N.M (fun j => W (j + k)) (W i))
      (fun m => match m with
        | 0 => (witL_val N.M (resV N.M h w) k σ'' i hi).symm
        | j + 1 => (shift_val N.M σ'' _ k hwl j).symm) _ f1
  · exact force_agree N.K N.M ψ k hψ (fun i hi => by
      rw [witL_val N.M (resV N.M h w) k σ'' i hi]; exact (N.M.P.obj e).refl _) hn

theorem tl_sup_r (k : Nat) (φs : Nat → GFm) (hφs : ∀ n, FVg k (φs n))
    (IH : ∀ n (B : SObj) (ρ' : Nat → (SynCat T).Hom B U1),
      force (JTc T K) (UStr T) B ρ' (φs n) ↔ Sem T k B ρ' (φs n))
    (A : SObj) (ρ : Nat → (SynCat T).Hom A U1) (h : Sem T k A ρ (.sup φs)) :
    force (JTc T K) (UStr T) A ρ (.sup φs) := by
  refine ⟨supS (JTc T K) (UStr T) ρ φs, ⟨imgFam T ρ k φs hφs, fun n => ⟨n, (IH n _ _).2
    (sem_img T k (φs n) (hφs n) A ρ)⟩, fun N c σ hφ => ?_⟩, fun _ _ hf => hf⟩
  refine N.K.trans (cov_tot T N ρ σ hφ k) (fun d g ⟨w, hw⟩ => ?_)
  match h N d (resV N.M g σ) w (force_stable N.K N.M A.φ g σ hφ) hw with
  | ⟨S', hS', hh'⟩ =>
  refine cov_mono N.K hS' (fun e hk hk' => ?_)
  match hh' e hk hk' with
  | ⟨n, hn⟩ =>
  have hB := img_hit T N k (φs n) (hφs n) ρ g hk σ hφ w hw hn
  exact ⟨n, resV N.M (N.D.comp hk g) σ, witL N.M (resV N.M (N.D.comp hk g) σ) A.n, len_witL N.M _ A.n,
    witL_agree N.M _ A.n, id_hits T N (subO A (imgF T ρ k (φs n)) (fv_imgF T ρ k (φs n) (hφs n))) _ hB⟩

theorem tl_sup (k : Nat) (φs : Nat → GFm) (hφs : ∀ n, FVg k (φs n))
    (IH : ∀ n (B : SObj) (ρ' : Nat → (SynCat T).Hom B U1),
      force (JTc T K) (UStr T) B ρ' (φs n) ↔ Sem T k B ρ' (φs n))
    (A : SObj) (ρ : Nat → (SynCat T).Hom A U1) :
    force (JTc T K) (UStr T) A ρ (.sup φs) ↔ Sem T k A ρ (.sup φs) :=
  ⟨tl_sup_l T K k φs IH A ρ, tl_sup_r T K k φs hφs IH A ρ⟩

end Gt

end Found

#print axioms Found.Gt.sem_pull
#print axioms Found.Gt.tl_sup_l
#print axioms Found.Gt.sem_img
#print axioms Found.Gt.img_hit
#print axioms Found.Gt.tl_sup
#print axioms Found.Gt.sem_res
#print axioms Found.Gt.tl_sup_r
