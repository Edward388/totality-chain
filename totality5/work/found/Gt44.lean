/-
  T194 (classifying topos), part 44. found/Gt44 — the truth lemma for ∃:
  forcing ∃y φ in the universal model is Sem. For ⇐ the covering arrow is
  the projection of the witness object onto A, and the witness is the
  projection onto y.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt43

namespace Found

namespace Gt

open Sh

variable (T : Seq → Prop) (K : CP.Classical')

theorem tl_ex_l (k : Nat) (φ : GFm)
    (IH : ∀ (B : SObj) (ρ' : Nat → (SynCat T).Hom B U1),
      force (JTc T K) (UStr T) B ρ' φ ↔ Sem T (k + 1) B ρ' φ)
    (A : SObj) (ρ : Nat → (SynCat T).Hom A U1) (h : force (JTc T K) (UStr T) A ρ (.ex φ)) :
    Sem T k A ρ (.ex φ) := by
  intro N c σ v hφ hv
  match h with
  | ⟨S, ⟨F, hF, hcov⟩, hh⟩ =>
  refine force_local N.K N.M N.closed _ v _ (hcov N c σ hφ) (fun d g ⟨n', σ', ys, hyl, he, hf⟩ => ?_)
  match hh _ (F.u n') (hF n') with
  | ⟨a, ha⟩ =>
  have sem := (IH _ _).1 ha
  have hB := ((F.u n').2.2.1 N d σ' ys hyl hf).1
  have hp := sem_pull T N (F.u n') ρ k σ' (resV N.M g σ) ys hyl hf he _ (sem_res T N ρ k g σ v hv)
  refine force_local N.K N.M N.closed _ _ _ (exN_wit N.K N.M a.1 1 σ' (a.2.2.2.1 N d σ' hB))
    (fun e h ⟨ds, hdl, fa⟩ => ?_)
  match ds, hdl with
  | [], hdl => exact Nat.noConfusion hdl
  | _ :: _ :: _, hdl => exact Nat.noConfusion (Nat.succ.inj hdl)
  | [y], _ =>
  have r := sem N e (resV N.M h σ') (extV N.M (resV N.M h (resV N.M g v)) y) (force_stable N.K N.M _ h σ' hB)
    (fun i hi => match i, hi with
      | 0, _ => fa
      | j + 1, hj => sem_res T N (fun i => (SynCat T).comp (F.u n') (ρ i)) k h σ' (resV N.M g v) hp j
          (Nat.lt_of_succ_lt_succ hj))
  exact ⟨maxS e, N.K.top e, fun _ h' _ => ⟨N.M.P.map h' y,
    force_resp N.K N.M φ (ext_res N.M h' _ y) (force_stable N.K N.M φ h' _ r)⟩⟩

theorem sem_exO (k : Nat) (φ : GFm) (hφ : FVg (k + 1) φ) (A : SObj) (ρ : Nat → (SynCat T).Hom A U1) :
    Sem T (k + 1) (exO T ρ k φ hφ)
      (extV (UStr T) (fun i => (SynCat T).comp (πA T ρ k φ hφ) (ρ i)) (πY T ρ k φ hφ)) φ := by
  intro N c σ v hE hv
  have e0 : (N.M.P.obj c).eqv (v 0) (σ 0) :=
    ((force_projF N.K N.M (exO T ρ k φ hφ) 1 0 σ [v 0] rfl).1 (hv 0 (Nat.succ_pos k))).2 0 (Nat.zero_lt_one)
  have hys := len_witL N.M (fun i => σ (i + 1)) A.n
  have hπ : force N.K N.M c (extLV N.M σ (witL N.M (fun i => σ (i + 1)) A.n)) (πA T ρ k φ hφ).1 :=
    (force_projF N.K N.M (exO T ρ k φ hφ) A.n 1 σ _ hys).2 ⟨hE, fun i hi => by
      rw [witL_val N.M _ A.n σ i hi]; exact (N.M.P.obj c).refl _⟩
  have hv' : ∀ i, i < k → force N.K N.M c (extV N.M (fun j => σ (j + 1)) (v (i + 1))) (ρ i).1 := fun i hi =>
    force_agree N.K N.M _ (1 + A.n) (ρ i).2.1
      (ext_agree1 N.M A.n (fun j hj => by rw [witL_val N.M _ A.n σ j hj]; exact (N.M.P.obj c).refl _) _)
      (comp_elim T (πA T ρ k φ hφ).2 (ρ i).2 N σ _ [v (i + 1)] hys rfl (hv (i + 1) (Nat.succ_lt_succ hi)) hπ)
  refine force_local N.K N.M N.closed φ v _ (exN_wit N.K N.M _ k σ hE.2) (fun d g ⟨ws, hwl, hb⟩ => ?_)
  have b := (force_exBody T N.K N.M ρ k φ (resV N.M g σ) ws hwl).1 hb
  refine force_agree N.K N.M φ (k + 1) hφ (fun m hm => ?_) b.2
  match m, hm with
  | 0, _ => exact N.M.P.map_eqv g ((N.M.P.obj c).symm e0)
  | i + 1, hi =>
    have hi' := Nat.lt_of_succ_lt_succ hi
    have r := force_resp N.K N.M _ (ext_res N.M g _ (v (i + 1))) (force_stable N.K N.M _ g _ (hv' i hi'))
    exact (ρ i).2.2.2.2 N d _ [_] [_] rfl rfl (b.1 i hi') r 0 (Nat.zero_lt_one)

theorem exO_hit (N : SModel T) (k : Nat) (φ : GFm) (hφ : FVg (k + 1) φ) {A : SObj} (ρ : Nat → (SynCat T).Hom A U1)
    {c d e : N.D.Ob} (g : N.D.Hom d c) (h : N.D.Hom e d) (σ : Nat → (N.M.P.obj c).car) (hφA : force N.K N.M c σ A.φ)
    (w : Nat → (N.M.P.obj d).car) (hw : ∀ i, i < k → force N.K N.M d (extV N.M (resV N.M g σ) (w i)) (ρ i).1)
    (y : (N.M.P.obj e).car) (hy : force N.K N.M e (extV N.M (resV N.M h w) y) φ) :
    force N.K N.M e (extV N.M (resV N.M (N.D.comp h g) σ) y) (exO T ρ k φ hφ).φ := by
  let σ'' := resV N.M (N.D.comp h g) σ
  let σE := extV N.M σ'' y
  have hwl := len_witL N.M (resV N.M h w) k
  refine ⟨(force_ren N.K N.M A.φ _ σE).2 (force_stable N.K N.M A.φ _ σ hφA),
    exN_of N.K N.M _ k σE _ hwl ((force_exBody T N.K N.M ρ k φ σE _ hwl).2 ⟨fun i hi => ?_, ?_⟩)⟩
  · rw [witL_val N.M (resV N.M h w) k σE i hi]
    exact force_resp N.K N.M _ (ext_resR T N g h σ (w i)) (force_stable N.K N.M _ h _ (hw i hi))
  · refine force_agree N.K N.M φ (k + 1) hφ (fun m hm => ?_) hy
    match m, hm with
    | 0, _ => exact (N.M.P.obj e).refl _
    | i + 1, hi =>
      show (N.M.P.obj e).eqv (resV N.M h w i) (extLV N.M σE (witL N.M (resV N.M h w) k) i)
      rw [witL_val N.M (resV N.M h w) k σE i (Nat.lt_of_succ_lt_succ hi)]
      exact (N.M.P.obj e).refl _

theorem tl_ex_r (k : Nat) (φ : GFm) (hφ : FVg (k + 1) φ)
    (IH : ∀ (B : SObj) (ρ' : Nat → (SynCat T).Hom B U1),
      force (JTc T K) (UStr T) B ρ' φ ↔ Sem T (k + 1) B ρ' φ)
    (A : SObj) (ρ : Nat → (SynCat T).Hom A U1) (h : Sem T k A ρ (.ex φ)) :
    force (JTc T K) (UStr T) A ρ (.ex φ) := by
  refine ⟨exS (JTc T K) (UStr T) ρ φ, ⟨⟨fun _ => exO T ρ k φ hφ, fun _ => πA T ρ k φ hφ⟩,
    fun _ => ⟨πY T ρ k φ hφ, (IH _ _).2 (sem_exO T k φ hφ A ρ)⟩, fun N c σ hφA => ?_⟩, fun _ _ hf => hf⟩
  refine N.K.trans (cov_tot T N ρ σ hφA k) (fun d g ⟨w, hw⟩ => ?_)
  match h N d (resV N.M g σ) w (force_stable N.K N.M A.φ g σ hφA) hw with
  | ⟨S', hS', hh'⟩ =>
  refine cov_mono N.K hS' (fun e hk hk' => ?_)
  match hh' e hk hk' with
  | ⟨y, hy⟩ =>
  let σ'' := resV N.M (N.D.comp hk g) σ
  have hE := exO_hit T N k φ hφ ρ g hk σ hφA w hw y hy
  have hl := len_witL N.M σ'' A.n
  refine ⟨0, extV N.M σ'' y, witL N.M σ'' A.n, hl, fun i hi => by
    rw [witL_val N.M σ'' A.n _ i hi]; exact (N.M.P.obj e).refl _, ?_⟩
  exact (force_projF N.K N.M (exO T ρ k φ hφ) A.n 1 _ _ hl).2 ⟨hE, fun i hi => by
    rw [witL_val N.M σ'' A.n _ i hi]; exact (N.M.P.obj e).refl _⟩

theorem tl_ex (k : Nat) (φ : GFm) (hφ : FVg (k + 1) φ)
    (IH : ∀ (B : SObj) (ρ' : Nat → (SynCat T).Hom B U1),
      force (JTc T K) (UStr T) B ρ' φ ↔ Sem T (k + 1) B ρ' φ)
    (A : SObj) (ρ : Nat → (SynCat T).Hom A U1) :
    force (JTc T K) (UStr T) A ρ (.ex φ) ↔ Sem T k A ρ (.ex φ) :=
  ⟨tl_ex_l T K k φ IH A ρ, tl_ex_r T K k φ hφ IH A ρ⟩

/-- the truth lemma for the universal model -/
theorem truth_lemma : (φ : GFm) → (k : Nat) → FVg k φ → ∀ (A : SObj) (ρ : Nat → (SynCat T).Hom A U1),
    force (JTc T K) (UStr T) A ρ φ ↔ Sem T k A ρ φ
  | .atom R l, k, hf, A, ρ => tl_atom T K k R l hf A ρ
  | .eq i j, k, hf, A, ρ => tl_eq T K k i j hf.1 hf.2 A ρ
  | .top, k, _, A, ρ => tl_top T K k A ρ
  | .conj a b, k, hf, A, ρ => tl_conj T K k a b A ρ (truth_lemma a k hf.1 A ρ) (truth_lemma b k hf.2 A ρ)
  | .sup φs, k, hf, A, ρ => tl_sup T K k φs hf (fun n B ρ' => truth_lemma (φs n) k (hf n) B ρ') A ρ
  | .ex φ, k, hf, A, ρ => tl_ex T K k φ hf (fun B ρ' => truth_lemma φ (k + 1) hf B ρ') A ρ

end Gt

end Found

#print axioms Found.Gt.tl_ex_l
#print axioms Found.Gt.sem_exO
#print axioms Found.Gt.exO_hit
#print axioms Found.Gt.tl_ex
#print axioms Found.Gt.truth_lemma
#print axioms Found.Gt.tl_ex_r
