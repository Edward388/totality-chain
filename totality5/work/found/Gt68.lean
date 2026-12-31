/-
  T194 (classifying topos), part 68. found/Gt68 — the comparison
  F(A) ≅ F_{N_F}(A) is natural in A: for θ : A → B, the components of
  F(θ)(x) and of x satisfy θ in N_F (the graph of θ, read through the key
  lemma). Hence F ≅ F_{N_F} as functors.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt67

namespace Found

namespace Gt

open Sh

variable (T : Seq → Prop)

/-- the components of u ; θ followed by those of u, padded by v -/
def selG {E A B : SObj} (u : (SynCat T).Hom E A) (θ : (SynCat T).Hom A B) (v : (SynCat T).Hom E U1) (i : Nat) :
    (SynCat T).Hom E U1 :=
  match Nat.decLt i B.n with
  | isTrue h => (SynCat T).comp ((SynCat T).comp u θ) (projA T B i h)
  | isFalse _ => selA T u v (subN i B.n)

theorem selG_lt {E A B : SObj} (u : (SynCat T).Hom E A) (θ : (SynCat T).Hom A B) (v : (SynCat T).Hom E U1) {i : Nat}
    (h : i < B.n) : selG T u θ v i = (SynCat T).comp ((SynCat T).comp u θ) (projA T B i h) := by
  unfold selG
  match Nat.decLt i B.n with
  | isTrue _ => rfl
  | isFalse h' => exact absurd h h'

theorem selG_ge {E A B : SObj} (u : (SynCat T).Hom E A) (θ : (SynCat T).Hom A B) (v : (SynCat T).Hom E U1) (j : Nat)
    (h : j < A.n) : selG T u θ v (j + B.n) = (SynCat T).comp u (projA T A j h) := by
  unfold selG
  match Nat.decLt (j + B.n) B.n with
  | isTrue h' => exact absurd h' (Nat.not_lt_of_le (Nat.le_add_left B.n j))
  | isFalse _ =>
    show selA T u v (subN (j + B.n) B.n) = _
    rw [subN_add, selA_lt T u v h]

/-- values of the graph components satisfy θ -/
theorem sem_graph {E A B : SObj} (u : (SynCat T).Hom E A) (θ : (SynCat T).Hom A B) (v : (SynCat T).Hom E U1) :
    Sem T (B.n + A.n) E (selG T u θ v) θ.1 := by
  intro N c σ w hE hw
  refine force_local N.K N.M N.closed θ.1 w _ (exN_wit N.K N.M _ A.n σ (u.2.2.2.1 N c σ hE)) (fun d g ⟨ys, hl, fu⟩ => ?_)
  have hA := (u.2.2.1 N d _ ys hl fu).2
  refine force_local N.K N.M N.closed θ.1 _ _ (exN_wit N.K N.M _ B.n _ (θ.2.2.2.1 N d _ hA)) (fun d' g' ⟨zs, hzl, fθ⟩ => ?_)
  let σ'' := resV N.M g' (resV N.M g σ)
  let ys'' := lmapG (N.M.P.map g') ys
  have hyk : lenG ys'' = A.n := (len_lmapG _ ys).trans hl
  have fu' : force N.K N.M d' (extLV N.M σ'' ys'') u.1 :=
    force_resp N.K N.M _ (res_block N.M g' _ ys) (force_stable N.K N.M _ g' _ fu)
  have fθ' : force N.K N.M d' (extLV N.M (extLV N.M σ'' ys'') zs) θ.1 :=
    force_resp N.K N.M _ (extLV_eqv N.M (res_block N.M g' _ ys) zs) fθ
  have fuθ : force N.K N.M d' (extLV N.M σ'' zs) ((SynCat T).comp u θ).1 :=
    comp_intro T (Y := A) (Z := B) θ.2.1 N σ'' ys'' zs hyk hzl fu' fθ'
  let W := resV N.M g' (resV N.M g w)
  have hw' : ∀ i, i < B.n + A.n → force N.K N.M d' (extV N.M σ'' (W i)) (selG T u θ v i).1 := fun i hi =>
    force_resp N.K N.M _ (ext_res N.M g' _ _) (force_stable N.K N.M _ g' _
      (force_resp N.K N.M _ (ext_res N.M g σ (w i)) (force_stable N.K N.M _ g _ (hw i hi))))
  refine force_agree N.K N.M θ.1 (B.n + A.n) θ.2.1 (fun i hi => ?_) fθ'
  match Nat.decLt i B.n with
  | isTrue h =>
    have f1 := hw' i hi
    rw [selG_lt T u θ v h] at f1
    have f2 := comp_elim T ((SynCat T).comp u θ).2 (projA T B i h).2 N σ'' zs [W i] hzl rfl f1 fuθ
    rw [extLV_lt N.M (extLV N.M σ'' ys'') σ'' zs i (by rw [hzl]; exact h)]
    exact (N.M.P.obj d').symm ((force_projA T B i h N _ _).1 f2).2
  | isFalse h => match not_lt_split h with
    | ⟨j, eq⟩ =>
      subst eq
      have hj : j < A.n := Nat.lt_of_add_lt_add_right (by rw [Nat.add_comm B.n A.n] at hi; exact hi)
      have f1 := hw' (j + B.n) hi
      rw [selG_ge T u θ v j hj] at f1
      have f2 := comp_elim T u.2 (projA T A j hj).2 N σ'' ys'' [W (j + B.n)] hyk rfl f1 fu'
      rw [shift_val N.M _ zs B.n hzl j]
      exact (N.M.P.obj d').symm ((force_projA T A j hj N _ _).1 f2).2

variable {D : ECat.{0, 0}} (K : GTop D) (F : EFun (SynCat T) (ShCat K)) (Kc : CP.Classical')
  (hF : FlatF K F) (hC : ContF (JTc T Kc) K F) (hT : ∀ σ, T σ → ∃ k, FVg k σ.lhs ∧ FVg k σ.rhs)

/-- the components of x and of F(θ)(x) are related by θ in N_F -/
theorem tau_rel {A B : SObj} (θ : (SynCat T).Hom A B) {c : D.Ob} (x : ((F.obj A).1.obj c).car) :
    RelT (NFModel T K F Kc hF hC hT) θ.1 ((tauN T K F Kc hF hC hT A).app c x).1
      ((tauN T K F Kc hF hC hT B).app c ((F.map θ).app c x)).1 := by
  intro d f ρ
  let PU := (F.obj U1).1
  let N := NFModel T K F Kc hF hC hT
  let X := (tauN T K F Kc hF hC hT A).app c x
  let Y := (tauN T K F Kc hF hC hT B).app c ((F.map θ).app c x)
  let V := tv N (tv N ρ (resT N f X.1)) (resT N f Y.1)
  let xf := (F.obj A).1.map f x
  refine force_local K (NFStr T K F) (nf_closed T K F) θ.1 V _ (repA_cov T K F Kc hF hC A xf)
    (fun d2 g ⟨E, u, v, z, hu⟩ => ?_)
  have rep : RepAt T K F (B.n + A.n) (resV (NFStr T K F) g V) (selG T u θ v) z := fun i hi => by
    show (PU.obj d2).eqv _ (PU.map g (V i))
    match Nat.decLt i B.n with
    | isTrue h =>
      rw [selG_lt T u θ v h]
      have q : V i = PU.map f ((F.map (projA T B i h)).app c ((F.map θ).app c x)) := tv_lt N _ _ h
      rw [q]
      refine (PU.obj d2).trans (fcomp T K F _ _ z) ((PU.obj d2).trans ((F.map _).app_eqv d2
        ((F.obj B).1.obj d2 |>.trans (fcomp T K F u θ z) ((F.map θ).app_eqv d2 hu))) ?_)
      exact (PU.obj d2).trans ((F.map _).app_eqv d2 ((F.map θ).nat g xf)) ((PU.obj d2).trans ((F.map _).nat g _)
        (PU.map_eqv g ((PU.obj d).trans ((F.map _).app_eqv d ((F.map θ).nat f x)) ((F.map _).nat f _))))
    | isFalse h => match not_lt_split h with
      | ⟨j, eq⟩ =>
        subst eq
        have hj : j < A.n := Nat.lt_of_add_lt_add_right (by rw [Nat.add_comm B.n A.n] at hi; exact hi)
        rw [selG_ge T u θ v j hj]
        have q : V (j + B.n) = PU.map f ((F.map (projA T A j hj)).app c x) := by
          show tv N (tv N ρ (resT N f X.1)) (resT N f Y.1) (j + B.n) = _
          rw [tv_ge, tv_lt N ρ _ hj]
          rfl
        rw [q]
        exact (PU.obj d2).trans (fcomp T K F u _ z) ((PU.obj d2).trans ((F.map _).app_eqv d2 hu)
          ((PU.obj d2).trans ((F.map _).nat g xf) (PU.map_eqv g ((F.map _).nat f x))))
  exact (key_lemma T K F Kc hF hC θ.1 (B.n + A.n) θ.2.1 d2 _ E (selG T u θ v) z rep).2
    (cov_mono K (K.top d2) (fun _ h _ => ⟨E, (SynCat T).id E, (F.obj E).1.map h z, F.map_id E _ _,
      sem_heq T (fun i _ => (SynCat T).hsymm ((SynCat T).id_comp _)) (sem_graph T u θ v)⟩))

/-- naturality of the comparison -/
theorem tau_nat {A B : SObj} (θ : (SynCat T).Hom A B) {c : D.Ob} (x : ((F.obj A).1.obj c).car) :
    ((FP (NFModel T K F Kc hF hC hT) B).obj c).eqv
      ((FN (NFModel T K F Kc hF hC hT) Kc (nf_inh T K F Kc hF hC hT)).map θ |>.app c ((tauN T K F Kc hF hC hT A).app c x))
      ((tauN T K F Kc hF hC hT B).app c ((F.map θ).app c x)) :=
  relT_uniq _ (nf_inh T K F Kc hF hC hT) θ.2 (fmap_rel _ Kc (nf_inh T K F Kc hF hC hT) θ.2 _) (tau_rel T K F Kc hF hC hT θ x)

/-- F ≅ F_{N_F}: componentwise inverse natural maps, natural in the syntactic arrows -/
theorem f_iso_fnf :
    (∀ (A : SObj) {c : D.Ob} (X : ((F.obj A).1.obj c).car),
      ((F.obj A).1.obj c).eqv ((tauInv T K F Kc hF hC hT A).app c ((tauN T K F Kc hF hC hT A).app c X)) X) ∧
    (∀ (A : SObj) {c : D.Ob} (t : ((FP (NFModel T K F Kc hF hC hT) A).obj c).car),
      ((FP (NFModel T K F Kc hF hC hT) A).obj c).eqv
        ((tauN T K F Kc hF hC hT A).app c ((tauInv T K F Kc hF hC hT A).app c t)) t) ∧
    (∀ {A B : SObj} (θ : (SynCat T).Hom A B) {c : D.Ob} (x : ((F.obj A).1.obj c).car),
      ((FP (NFModel T K F Kc hF hC hT) B).obj c).eqv
        ((FN (NFModel T K F Kc hF hC hT) Kc (nf_inh T K F Kc hF hC hT)).map θ |>.app c ((tauN T K F Kc hF hC hT A).app c x))
        ((tauN T K F Kc hF hC hT B).app c ((F.map θ).app c x))) :=
  ⟨fun A _ X => tau_inv_l T K F Kc hF hC hT A X, fun A _ t => tau_inv_r T K F Kc hF hC hT A t,
   fun θ _ x => tau_nat T K F Kc hF hC hT θ x⟩

end Gt

end Found

#print axioms Found.Gt.sem_graph
#print axioms Found.Gt.tau_rel
#print axioms Found.Gt.tau_nat
#print axioms Found.Gt.f_iso_fnf
#print axioms Found.Gt.selG_lt
#print axioms Found.Gt.selG_ge
