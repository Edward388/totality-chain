/-
  T194 (classifying topos), part 66. found/Gt66 — comparing F with the
  functor of its model: an element e ∈ F(A) gives the tuple of its
  components F(π_i)(e), which satisfies A.φ in N_F (read through the key
  lemma, representing the components by a generalized element over A).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt65

namespace Found

namespace Gt

open Sh

variable (T : Seq → Prop)

/-- the components of u : E → A, padded by v -/
def selA {E A : SObj} (u : (SynCat T).Hom E A) (v : (SynCat T).Hom E U1) (i : Nat) : (SynCat T).Hom E U1 :=
  match Nat.decLt i A.n with
  | isTrue h => (SynCat T).comp u (projA T A i h)
  | isFalse _ => v

theorem selA_lt {E A : SObj} (u : (SynCat T).Hom E A) (v : (SynCat T).Hom E U1) {i : Nat} (h : i < A.n) :
    selA T u v i = (SynCat T).comp u (projA T A i h) := by
  unfold selA
  match Nat.decLt i A.n with
  | isTrue _ => rfl
  | isFalse h' => exact absurd h h'

/-- values of the components of an arrow into A satisfy A.φ -/
theorem sem_via {E A : SObj} (u : (SynCat T).Hom E A) (v : (SynCat T).Hom E U1) : Sem T A.n E (selA T u v) A.φ := by
  intro N c σ w hE hw
  refine force_local N.K N.M N.closed A.φ w _ (exN_wit N.K N.M _ A.n σ (u.2.2.2.1 N c σ hE)) (fun d g ⟨ys, hl, fu⟩ => ?_)
  have hA := (u.2.2.1 N d _ ys hl fu).2
  refine force_agree N.K N.M A.φ A.n A.fv (fun i hi => ?_) hA
  have f1 := force_resp N.K N.M _ (ext_res N.M g σ (w i)) (force_stable N.K N.M _ g _ (hw i hi))
  rw [selA_lt T u v hi] at f1
  have f2 := comp_elim T u.2 (projA T A i hi).2 N _ ys [_] hl rfl f1 fu
  exact (N.M.P.obj d).symm ((force_projA T A i hi N _ _).1 f2).2

variable {D : ECat.{0, 0}} (K : GTop D) (F : EFun (SynCat T) (ShCat K)) (Kc : CP.Classical') (hF : FlatF K F)
  (hC : ContF (JTc T Kc) K F) (hT : ∀ σ, T σ → ∃ k, FVg k σ.lhs ∧ FVg k σ.rhs)

/-- stages where X comes from a generalized element with an extra element-arrow -/
def RepA (A : SObj) {d : D.Ob} (X : ((F.obj A).1.obj d).car) : Sieve D d where
  S := fun {d'} g => ∃ (E : SObj) (u : (SynCat T).Hom E A) (_ : (SynCat T).Hom E U1) (z : ((F.obj E).1.obj d').car),
    ((F.obj A).1.obj d').eqv ((F.map u).app d' z) ((F.obj A).1.map g X)
  resp := fun h ⟨E, u, v, z, hu⟩ => ⟨E, u, v, z, ((F.obj A).1.obj _).trans hu ((F.obj A).1.map_resp X h)⟩
  stable := fun {_ _} {g} ⟨E, u, v, z, hu⟩ h => ⟨E, u, v, (F.obj E).1.map h z,
    ((F.obj A).1.obj _).trans ((F.map u).nat h z) (((F.obj A).1.obj _).trans ((F.obj A).1.map_eqv h hu)
      (((F.obj A).1.obj _).symm ((F.obj A).1.map_comp h g X)))⟩

include Kc hF hC in
theorem repA_cov (A : SObj) {d : D.Ob} (X : ((F.obj A).1.obj d).car) : K.cov (RepA T K F A X) :=
  K.trans (inhU_cov T K F Kc hF hC d) (fun _ g1 ⟨p, _⟩ => cov_mono K (hF.pair ((F.obj A).1.map g1 X) p)
    (fun _ g2 ⟨E, u, v, z, hu, _⟩ => ⟨E, u, v, z, ((F.obj A).1.obj _).trans hu
      (((F.obj A).1.obj _).symm ((F.obj A).1.map_comp g2 g1 X))⟩))

/-- the components of an element satisfy A.φ in N_F -/
theorem comp_sat (A : SObj) {d : D.Ob} (X : ((F.obj A).1.obj d).car) (ρ : Nat → ((F.obj U1).1.obj d).car) :
    force K (NFStr T K F) d (tv (NFModel T K F Kc hF hC hT) ρ (fun i h => (F.map (projA T A i h)).app d X)) A.φ := by
  let PU := (F.obj U1).1
  let N := NFModel T K F Kc hF hC hT
  let V := tv N ρ (fun i h => (F.map (projA T A i h)).app d X)
  refine force_local K (NFStr T K F) (nf_closed T K F) A.φ V _ (repA_cov T K F Kc hF hC A X)
    (fun d2 g ⟨E, u, v, z, hu⟩ => ?_)
  have rep : RepAt T K F A.n (resV (NFStr T K F) g V) (selA T u v) z := fun i hi => by
    rw [selA_lt T u v hi]
    have q : V i = (F.map (projA T A i hi)).app d X := tv_lt N ρ _ hi
    show (PU.obj d2).eqv _ (PU.map g (V i))
    rw [q]
    exact (PU.obj d2).trans (fcomp T K F u _ z) ((PU.obj d2).trans ((F.map _).app_eqv d2 hu) ((F.map _).nat g X))
  refine (key_lemma T K F Kc hF hC A.φ A.n A.fv d2 _ E (selA T u v) z rep).2 ?_
  exact cov_mono K (K.top d2) (fun _ h _ => ⟨E, (SynCat T).id E, (F.obj E).1.map h z, F.map_id E _ _,
    sem_heq T (fun i _ => (SynCat T).hsymm ((SynCat T).id_comp _)) (sem_via T u v)⟩)

/-- the comparison map F(A) → F_{N_F}(A) -/
def tauN (A : SObj) : PNat (F.obj A).1 (FP (NFModel T K F Kc hF hC hT) A) where
  app d X := ⟨fun i h => (F.map (projA T A i h)).app d X, fun d' f ρ =>
    force_resp K (NFStr T K F) A.φ (tv_eqv (NFModel T K F Kc hF hC hT) (fun i h => (F.map (projA T A i h)).nat f X)
      (fun _ => ((F.obj U1).1.obj d').refl _)) (comp_sat T K F Kc hF hC hT A ((F.obj A).1.map f X) ρ)⟩
  app_eqv d {_ _} h i hi := (F.map (projA T A i hi)).app_eqv d h
  nat f X i hi := (F.map (projA T A i hi)).nat f X

end Gt

end Found

#print axioms Found.Gt.sem_via
#print axioms Found.Gt.repA_cov
#print axioms Found.Gt.comp_sat
#print axioms Found.Gt.tauN
#print axioms Found.Gt.selA_lt
