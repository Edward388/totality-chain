/-
  T194 (classifying topos), part 67. found/Gt67 — every tuple of F(U1)
  satisfying A.φ in N_F is the tuple of components of an element of F(A):
  locally (key lemma) the tuple comes from a generalized element on which
  A.φ holds, i.e. from a tuple arrow into A; the local elements glue (F(A)
  is a sheaf, components are jointly monic). Hence F(A) ≅ F_{N_F}(A).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt66

namespace Found

namespace Gt

open Sh

variable (T : Seq → Prop) {D : ECat.{0, 0}} (K : GTop D) (F : EFun (SynCat T) (ShCat K)) (Kc : CP.Classical')
  (hF : FlatF K F) (hC : ContF (JTc T Kc) K F) (hT : ∀ σ, T σ → ∃ k, FVg k σ.lhs ∧ FVg k σ.rhs)

/-- stages where the tuple comes from an element of F(A) -/
def LocA (A : SObj) {c : D.Ob} (t : Tup (NFModel T K F Kc hF hC hT) A.n c) : Sieve D c where
  S := fun {d} g => ∃ X : ((F.obj A).1.obj d).car, ∀ i (h : i < A.n),
    ((F.obj U1).1.obj d).eqv ((F.map (projA T A i h)).app d X) ((F.obj U1).1.map g (t i h))
  resp := fun e ⟨X, hX⟩ => ⟨X, fun i h => ((F.obj U1).1.obj _).trans (hX i h) ((F.obj U1).1.map_resp _ e)⟩
  stable := fun {_ _} {g} ⟨X, hX⟩ k => ⟨(F.obj A).1.map k X, fun i h => ((F.obj U1).1.obj _).trans
    ((F.map (projA T A i h)).nat k X) (((F.obj U1).1.obj _).trans ((F.obj U1).1.map_eqv k (hX i h))
      (((F.obj U1).1.obj _).symm ((F.obj U1).1.map_comp k g _)))⟩

theorem locA_cov (A : SObj) {c : D.Ob} (t : ((FP (NFModel T K F Kc hF hC hT) A).obj c).car) :
    K.cov (LocA T K F Kc hF hC hT A t.1) := by
  let C := SynCat T
  let PU := (F.obj U1).1
  let N := NFModel T K F Kc hF hC hT
  refine K.trans (inhU_cov T K F Kc hF hC c) (fun d1 g1 ⟨p, _⟩ => ?_)
  let v := tv N (fun _ => p) (resT N g1 t.1)
  refine K.trans (rep_ex T K F hF (inhU_cov T K F Kc hF hC) A.n d1 v) (fun d2 g2 ⟨E, ρ, e, r⟩ => ?_)
  have sat := t.2 d2 (D.comp g2 g1) (fun _ => PU.map g2 p)
  have hv : force K (NFStr T K F) d2 (resV (NFStr T K F) g2 v) A.φ :=
    force_eqval K (NFStr T K F) (fun i => (res_tv N g2 (fun _ => p) (resT N g1 t.1) i).symm) A.φ
      (force_resp K (NFStr T K F) A.φ (tv_eqv N (fun i h => PU.map_comp g2 g1 (t.1 i h))
        (fun _ => (PU.obj d2).refl _)) sat)
  refine cov_mono K ((key_lemma T K F Kc hF hC A.φ A.n A.fv d2 _ E ρ e r).1 hv) (fun d3 g3 ⟨E', w, e', h1, s⟩ => ?_)
  let θ := tupH T (fun i => C.comp w (ρ i)) s
  refine ⟨(F.map θ).app d3 e', fun i h => ?_⟩
  have c1 : (PU.obj d3).eqv ((F.map (projA T A i h)).app d3 ((F.map θ).app d3 e')) ((F.map (C.comp w (ρ i))).app d3 e') :=
    (PU.obj d3).trans ((PU.obj d3).symm (fcomp T K F θ (projA T A i h) e'))
      (F.map_resp (tup_proj T (fun i => C.comp w (ρ i)) s i h) d3 e')
  have c2 : (PU.obj d3).eqv ((F.map (C.comp w (ρ i))).app d3 e') (PU.map g3 (PU.map g2 (v i))) :=
    (PU.obj d3).trans (fcomp T K F w (ρ i) e') ((PU.obj d3).trans ((F.map (ρ i)).app_eqv d3 h1)
      ((PU.obj d3).trans ((F.map (ρ i)).nat g3 e) (PU.map_eqv g3 (r i h))))
  have c3 : (PU.obj d3).eqv (PU.map g3 (PU.map g2 (v i))) (PU.map (D.comp (D.comp g3 g2) g1) (t.1 i h)) := by
    have q : v i = PU.map g1 (t.1 i h) := tv_lt N _ _ h
    rw [q]
    exact (PU.obj d3).trans ((PU.obj d3).symm (PU.map_comp g3 g2 _)) ((PU.obj d3).trans
      ((PU.obj d3).symm (PU.map_comp (D.comp g3 g2) g1 _)) ((PU.obj d3).refl _))
  exact (PU.obj d3).trans c1 ((PU.obj d3).trans c2 c3)

theorem locA_ex (A : SObj) {c : D.Ob} (t : ((FP (NFModel T K F Kc hF hC hT) A).obj c).car) :
    ∃ X : ((F.obj A).1.obj c).car, ∀ i (h : i < A.n),
      ((F.obj U1).1.obj c).eqv ((F.map (projA T A i h)).app c X) (t.1 i h) := by
  let PU := (F.obj U1).1
  let PA := (F.obj A).1
  let S := LocA T K F Kc hF hC hT A t.1
  have hS := locA_cov T K F Kc hF hC hT A t
  let P := fun {d : D.Ob} (f : D.Hom d c) (X : (PA.obj d).car) => ∀ i (h : i < A.n),
    (PU.obj d).eqv ((F.map (projA T A i h)).app d X) (PU.map f (t.1 i h))
  let pick : {d : D.Ob} → (f : D.Hom d c) → S.S f → (PA.obj d).car := fun f hf => Kc.ch (P f) hf
  have pk : ∀ {d} (f : D.Hom d c) (hf : S.S f), P f (pick f hf) := fun f hf => Kc.ch_spec (P f) hf
  let m : MFam PA S :=
    ⟨fun f hf => pick f hf,
     fun {_} {f f'} hf hf' e => proj_monic T K F hF _ _ (fun i h => (PU.obj _).trans (pk f hf i h)
       ((PU.obj _).trans (PU.map_resp _ e) ((PU.obj _).symm (pk f' hf' i h)))),
     fun f hf g => proj_monic T K F hF _ _ (fun i h => (PU.obj _).trans (pk _ (S.stable hf g) i h)
       ((PU.obj _).trans (PU.map_comp g f _) ((PU.obj _).trans (PU.map_eqv g ((PU.obj _).symm (pk f hf i h)))
         ((PU.obj _).symm ((F.map (projA T A i h)).nat g _)))))⟩
  match ((F.obj A).2 c S hS m).1 with
  | ⟨X0, hX0⟩ =>
  exact ⟨X0, fun i h => sheaf_sep K PU (F.obj U1).2 c S hS _ _ (fun d f hf =>
    (PU.obj d).trans ((PU.obj d).symm ((F.map (projA T A i h)).nat f X0)) ((PU.obj d).trans
      ((F.map (projA T A i h)).app_eqv d (hX0 d f hf)) (pk f hf i h)))⟩

/-- the inverse comparison F_{N_F}(A) → F(A) -/
def tauInv (A : SObj) : PNat (FP (NFModel T K F Kc hF hC hT) A) (F.obj A).1 where
  app _ t := Kc.ch _ (locA_ex T K F Kc hF hC hT A t)
  app_eqv _ {t t'} h := proj_monic T K F hF _ _ (fun i hi => ((F.obj U1).1.obj _).trans
    (Kc.ch_spec _ (locA_ex T K F Kc hF hC hT A t) i hi) (((F.obj U1).1.obj _).trans (h i hi)
      (((F.obj U1).1.obj _).symm (Kc.ch_spec _ (locA_ex T K F Kc hF hC hT A t') i hi))))
  nat f t := proj_monic T K F hF _ _ (fun i hi => ((F.obj U1).1.obj _).trans
    (Kc.ch_spec _ (locA_ex T K F Kc hF hC hT A _) i hi) (((F.obj U1).1.obj _).symm (((F.obj U1).1.obj _).trans
      ((F.map (projA T A i hi)).nat f _) ((F.obj U1).1.map_eqv f (Kc.ch_spec _ (locA_ex T K F Kc hF hC hT A t) i hi)))))

theorem tau_inv_l (A : SObj) {c : D.Ob} (X : ((F.obj A).1.obj c).car) :
    ((F.obj A).1.obj c).eqv ((tauInv T K F Kc hF hC hT A).app c ((tauN T K F Kc hF hC hT A).app c X)) X :=
  proj_monic T K F hF _ _ (fun i hi => Kc.ch_spec _ (locA_ex T K F Kc hF hC hT A _) i hi)

theorem tau_inv_r (A : SObj) {c : D.Ob} (t : ((FP (NFModel T K F Kc hF hC hT) A).obj c).car) :
    ((FP (NFModel T K F Kc hF hC hT) A).obj c).eqv ((tauN T K F Kc hF hC hT A).app c ((tauInv T K F Kc hF hC hT A).app c t)) t :=
  fun i hi => Kc.ch_spec _ (locA_ex T K F Kc hF hC hT A t) i hi

end Gt

end Found

#print axioms Found.Gt.LocA
#print axioms Found.Gt.locA_cov
#print axioms Found.Gt.locA_ex
#print axioms Found.Gt.tauInv
#print axioms Found.Gt.tau_inv_l
#print axioms Found.Gt.tau_inv_r
