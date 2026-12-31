/-
  T194 (classifying topos), part 60. found/Gt60 — the key lemma for N_F,
  existential quantification: a generalized element on which ∃y φ holds is
  covered (in J_T) by the projection from the witness object, and
  continuity of F brings the cover down to the stages; conversely a local
  witness is combined with the representation by flatness.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt59

namespace Found

namespace Gt

open Sh

variable (T : Seq → Prop)

/-- the arrows into A along which a witness exists -/
def ExSv {A : SObj} (ρ : Nat → (SynCat T).Hom A U1) (k : Nat) (φ : GFm) : Sieve (SynCat T) A where
  S := fun {B} u => ∃ a : (SynCat T).Hom B U1, Sem T (k + 1) B (extV (UStr T) (fun i => (SynCat T).comp u (ρ i)) a) φ
  resp := fun {_} {u _} e ⟨a, s⟩ => ⟨a, sem_heq T (ρ := extV (UStr T) (fun i => (SynCat T).comp u (ρ i)) a) (fun i _ => match i with
    | 0 => (SynCat T).hrefl a
    | j + 1 => (SynCat T).comp_resp e ((SynCat T).hrefl (ρ j))) s⟩
  stable := fun {_ _} {u} ⟨a, s⟩ g => ⟨(SynCat T).comp g a, sem_heq T
    (ρ := fun i => (SynCat T).comp g (extV (UStr T) (fun i => (SynCat T).comp u (ρ i)) a i)) (fun i _ => match i with
    | 0 => (SynCat T).hrefl _
    | j + 1 => (SynCat T).hsymm ((SynCat T).assoc g u (ρ j))) (sem_pre T g _ s)⟩

theorem ex_hit_cov (k : Nat) (φ : GFm) (hφ : FVg (k + 1) φ) {A : SObj} (ρ : Nat → (SynCat T).Hom A U1)
    (h : Sem T k A ρ (.ex φ)) :
    ∀ (N : SModel T) c (σ : Nat → (N.M.P.obj c).car), force N.K N.M c σ A.φ →
      N.K.cov (hitF T N (⟨fun _ => exO T ρ k φ hφ, fun _ => πA T ρ k φ hφ⟩ : CFam T A) σ) := by
  intro N c σ hφA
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

theorem exSv_cov (Kc : CP.Classical') (k : Nat) (φ : GFm) (hφ : FVg (k + 1) φ) {A : SObj}
    (ρ : Nat → (SynCat T).Hom A U1) (h : Sem T k A ρ (.ex φ)) : (JTc T Kc).cov (ExSv T ρ k φ) :=
  ⟨⟨fun _ => exO T ρ k φ hφ, fun _ => πA T ρ k φ hφ⟩, fun _ => ⟨πY T ρ k φ hφ, sem_exO T k φ hφ A ρ⟩,
   ex_hit_cov T k φ hφ ρ h⟩

variable {D : ECat.{0, 0}} (K : GTop D) (F : EFun (SynCat T) (ShCat K))

theorem kl_ex_l (hF : FlatF K F) (k : Nat) (φ : GFm) (IH : KLst T K F φ (k + 1)) {c : D.Ob}
    (v : Nat → ((F.obj U1).1.obj c).car) {E : SObj} (ρ : Nat → (SynCat T).Hom E U1) (e : ((F.obj E).1.obj c).car)
    (r : RepAt T K F k v ρ e) (h : force K (NFStr T K F) c v (.ex φ)) : K.cov (FacS T K F k (.ex φ) ρ e) := by
  let C := SynCat T
  let PU := (F.obj U1).1
  match h with
  | ⟨S, hS, hh⟩ =>
  refine K.trans hS (fun d f hf => ?_)
  match hh d f hf with
  | ⟨a, ha⟩ =>
  refine K.trans (hF.pair ((F.obj E).1.map f e) a) (fun d' g ⟨E3, u, wa, e3, k1, k2⟩ => ?_)
  let ρ' := extV (UStr T) (fun i => C.comp u (ρ i)) wa
  let v' := extV (NFStr T K F) (resV (NFStr T K F) g (resV (NFStr T K F) f v)) (PU.map g a)
  have rep' : RepAt T K F (k + 1) v' ρ' e3 := fun i hi => match i, hi with
    | 0, _ => k2
    | j + 1, hj => (PU.obj d').trans (fcomp T K F u (ρ j) e3) ((PU.obj d').trans ((F.map (ρ j)).app_eqv d' k1)
        ((PU.obj d').trans ((F.map (ρ j)).nat g _) (PU.map_eqv g ((PU.obj d).trans ((F.map (ρ j)).nat f e)
          (PU.map_eqv f (r j (Nat.lt_of_succ_lt_succ hj)))))))
  have hφ' : force K (NFStr T K F) d' v' φ :=
    force_resp K (NFStr T K F) φ (ext_res (NFStr T K F) g _ a) (force_stable K (NFStr T K F) φ g _ ha)
  refine cov_mono K ((IH d' v' E3 ρ' e3 rep').1 hφ') (fun d'' g'' ⟨E4, w4, e4, h4, s4⟩ =>
    ⟨E4, C.comp w4 u, e4, ?_, ?_⟩)
  · have k1' : ((F.obj E).1.obj d').eqv ((F.map u).app d' e3) ((F.obj E).1.map (D.comp g f) e) :=
      ((F.obj E).1.obj d').trans k1 (((F.obj E).1.obj d').symm ((F.obj E).1.map_comp g f e))
    exact ((F.obj E).1.obj d'').trans (fac_comp T K F u w4 (D.comp g f) g'' k1' h4)
      ((F.obj E).1.map_resp e (D.hsymm (D.assoc g'' g f)))
  · intro N c0 σ v'' hE hv
    have hT := (C.comp w4 wa).2.2.2.1 N c0 σ hE
    refine force_local N.K N.M N.closed _ v'' _ (exN_wit N.K N.M _ 1 σ hT) (fun d0 h0 ⟨ys, hyl, fy⟩ => ?_)
    match ys, hyl with
    | [], hyl => exact Nat.noConfusion hyl
    | _ :: _ :: _, hyl => exact Nat.noConfusion (Nat.succ.inj hyl)
    | [y], _ =>
    have q := s4 N d0 (resV N.M h0 σ) (extV N.M (resV N.M h0 v'') y) (force_stable N.K N.M _ h0 σ hE)
      (fun i hi => match i, hi with
        | 0, _ => fy
        | j + 1, hj => (C.htrans (C.assoc w4 u (ρ j)) (C.hrefl _) N d0 (resV N.M h0 σ) [_] rfl).1
            (force_resp N.K N.M _ (ext_res N.M h0 σ (v'' j))
              (force_stable N.K N.M _ h0 _ (hv j (Nat.lt_of_succ_lt_succ hj)))))
    exact ⟨maxS d0, N.K.top d0, fun _ h' _ => ⟨N.M.P.map h' y,
      force_resp N.K N.M φ (ext_res N.M h' _ y) (force_stable N.K N.M φ h' _ q)⟩⟩

theorem kl_ex_r (Kc : CP.Classical') (hC : ContF (JTc T Kc) K F) (k : Nat) (φ : GFm) (hφ : FVg (k + 1) φ)
    (IH : KLst T K F φ (k + 1)) {c : D.Ob} (v : Nat → ((F.obj U1).1.obj c).car) {E : SObj}
    (ρ : Nat → (SynCat T).Hom E U1) (e : ((F.obj E).1.obj c).car) (r : RepAt T K F k v ρ e)
    (h : K.cov (FacS T K F k (.ex φ) ρ e)) : force K (NFStr T K F) c v (.ex φ) := by
  let C := SynCat T
  let PU := (F.obj U1).1
  refine force_local K (NFStr T K F) (nf_closed T K F) _ v _ h (fun d g ⟨E', w, e', h1, s⟩ => ?_)
  refine ⟨HitS K F (ExSv T (fun i => C.comp w (ρ i)) k φ) e',
    hC E' _ (exSv_cov T Kc k φ hφ _ s) d e', fun d' g' ⟨B, u, ⟨a, sa⟩, y, hy⟩ => ⟨(F.map a).app d' y, ?_⟩⟩
  have fac := fac_comp T K F w u g g' h1 hy
  let ρ0 := extV (UStr T) (fun i => C.comp u (C.comp w (ρ i))) a
  let v0 := extV (NFStr T K F) (resV (NFStr T K F) (D.comp g' g) v) ((F.map a).app d' y)
  have rep0 : RepAt T K F (k + 1) v0 ρ0 y := fun i hi => match i, hi with
    | 0, _ => (PU.obj d').refl _
    | j + 1, hj => (PU.obj d').trans (F.map_resp (C.hsymm (C.assoc u w (ρ j))) d' y) ((PU.obj d').trans
        (fcomp T K F (C.comp u w) (ρ j) y) ((PU.obj d').trans ((F.map (ρ j)).app_eqv d' fac)
          ((PU.obj d').trans ((F.map (ρ j)).nat (D.comp g' g) e) (PU.map_eqv _ (r j (Nat.lt_of_succ_lt_succ hj))))))
  have mem : (FacS T K F (k + 1) φ ρ0 y).S (D.id d') :=
    ⟨B, C.id B, y, ((F.obj B).1.obj d').trans (F.map_id B d' y) (((F.obj B).1.obj d').symm ((F.obj B).1.map_id d' y)),
      sem_heq T (fun i _ => C.hsymm (C.id_comp (ρ0 i))) sa⟩
  have hcov : K.cov (FacS T K F (k + 1) φ ρ0 y) :=
    cov_mono K (K.top d') (fun _ h' _ => (FacS T K F (k + 1) φ ρ0 y).resp (D.comp_id h')
      ((FacS T K F (k + 1) φ ρ0 y).stable mem h'))
  have f1 := (IH d' v0 B ρ0 y rep0).2 hcov
  exact force_resp K (NFStr T K F) φ (extV_eqv (NFStr T K F)
    (fun i => ((F.obj U1).1.obj d').symm (res_comp (NFStr T K F) g g' v i)) _) f1

theorem kl_ex (Kc : CP.Classical') (hF : FlatF K F) (hC : ContF (JTc T Kc) K F) (k : Nat) (φ : GFm)
    (hφ : FVg (k + 1) φ) (IH : KLst T K F φ (k + 1)) : KLst T K F (.ex φ) k :=
  fun _ v _ ρ e r => ⟨kl_ex_l T K F hF k φ IH v ρ e r, kl_ex_r T K F Kc hC k φ hφ IH v ρ e r⟩

/-- the key lemma for N_F -/
theorem key_lemma (Kc : CP.Classical') (hF : FlatF K F) (hC : ContF (JTc T Kc) K F) :
    (φ : GFm) → (k : Nat) → FVg k φ → KLst T K F φ k
  | .atom R l, k, hf => kl_atom T K F hF k R l hf
  | .eq i j, k, hf => kl_eq T K F hF k i j hf.1 hf.2
  | .top, k, _ => kl_top T K F k
  | .conj a b, k, hf => kl_conj T K F hF k a b (key_lemma Kc hF hC a k hf.1) (key_lemma Kc hF hC b k hf.2)
  | .sup φs, k, hf => kl_sup T K F Kc hC k φs hf (fun n => key_lemma Kc hF hC (φs n) k (hf n))
  | .ex φ, k, hf => kl_ex T K F Kc hF hC k φ hf (key_lemma Kc hF hC φ (k + 1) hf)

end Gt

end Found

#print axioms Found.Gt.ExSv
#print axioms Found.Gt.exSv_cov
#print axioms Found.Gt.kl_ex
#print axioms Found.Gt.key_lemma
#print axioms Found.Gt.ex_hit_cov
#print axioms Found.Gt.kl_ex_l
#print axioms Found.Gt.kl_ex_r
