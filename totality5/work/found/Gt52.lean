/-
  T194 (classifying topos), part 52. found/Gt52 — the third filtering
  condition: if two arrows u, v : A → B agree on x ∈ F_N(A), then x comes
  from the equalizer subobject [x̄ : A.φ ∧ ∃ȳ (u(ȳ, x̄) ∧ v(ȳ, x̄))], whose
  inclusion equalizes u and v. Hence F_N is flat (filtering).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt51

namespace Found

namespace Gt

open Sh

section Gen

variable {C D : ECat.{0, 0}} (K : GTop D) (F : EFun C (ShCat K))

def EqzS {A B : C.Ob} (u v : C.Hom A B) {c : D.Ob} (x : ((F.obj A).1.obj c).car) : Sieve D c where
  S := fun {d} g => ∃ (E : C.Ob) (w : C.Hom E A) (z : ((F.obj E).1.obj d).car),
    C.heq (C.comp w u) (C.comp w v) ∧ ((F.obj A).1.obj d).eqv ((F.map w).app d z) ((F.obj A).1.map g x)
  resp := fun e ⟨E, w, z, h1, h2⟩ => ⟨E, w, z, h1, ((F.obj A).1.obj _).trans h2 ((F.obj A).1.map_resp x e)⟩
  stable := fun {_ _} {g} ⟨E, w, z, h1, h2⟩ h => ⟨E, w, (F.obj E).1.map h z, h1,
    ((F.obj A).1.obj _).trans ((F.map w).nat h z) (((F.obj A).1.obj _).trans ((F.obj A).1.map_eqv h h2)
      (((F.obj A).1.obj _).symm ((F.obj A).1.map_comp h g x)))⟩

/-- flat (filtering) functors into sheaves -/
structure FlatF : Prop where
  ne : ∀ c, K.cov (NeS K F c)
  pair : ∀ {A B : C.Ob} {c : D.Ob} (x : ((F.obj A).1.obj c).car) (y : ((F.obj B).1.obj c).car), K.cov (PairS K F x y)
  eqz : ∀ {A B : C.Ob} (u v : C.Hom A B) {c : D.Ob} (x : ((F.obj A).1.obj c).car),
    ((F.obj B).1.obj c).eqv ((F.map u).app c x) ((F.map v).app c x) → K.cov (EqzS K F u v x)

end Gen

variable (T : Seq → Prop)

/-- composing with a subobject inclusion restricts to the subobject -/
theorem comp_incl_g (A : SObj) (ψ : GFm) (hψ : FVg A.n ψ)
    (hs : ∀ (N : SModel T) c (ρ : Nat → (N.M.P.obj c).car), force N.K N.M c ρ ψ → force N.K N.M c ρ A.φ)
    {B : SObj} (a : (SynCat T).Hom A B) (N : SModel T) {c : N.D.Ob} (σ : Nat → (N.M.P.obj c).car)
    (ys : List (N.M.P.obj c).car) (hyl : lenG ys = B.n) :
    force N.K N.M c (extLV N.M σ ys) ((SynCat T).comp (inclH T A ψ hψ hs) a).1 ↔
      force N.K N.M c σ ψ ∧ force N.K N.M c (extLV N.M σ ys) a.1 := by
  have hwl : lenG (witL N.M σ A.n) = A.n := len_witL N.M σ A.n
  have ag : ∀ i, i < B.n + A.n → (N.M.P.obj c).eqv (extLV N.M (extLV N.M σ (witL N.M σ A.n)) ys i) (extLV N.M σ ys i) :=
    agree_blocks N.M _ _ _ _ B.n A.n hyl hyl (fun i hi => by
      rw [extLV_lt N.M (extLV N.M σ (witL N.M σ A.n)) σ ys i (by rw [hyl]; exact hi)]
      exact (N.M.P.obj c).refl _) (witL_agree N.M σ A.n)
  constructor
  · intro h
    have hB : force N.K N.M c σ ψ := (((SynCat T).comp (inclH T A ψ hψ hs) a).2.2.1 N c σ ys hyl h).1
    have g := comp_elim T (incl_arr T A ψ hψ hs) a.2 N σ (witL N.M σ A.n) ys hwl hyl h (id_hits T N (subO A ψ hψ) σ hB)
    exact ⟨hB, force_agree N.K N.M _ (B.n + A.n) a.2.1 ag g⟩
  · intro ⟨hB, ha⟩
    exact comp_intro T (Y := A) (Z := B) a.2.1 N σ (witL N.M σ A.n) ys hwl hyl (id_hits T N (subO A ψ hψ) σ hB)
      (force_agree N.K N.M _ (B.n + A.n) a.2.1 (fun i hi => (N.M.P.obj c).symm (ag i hi)) ha)

section Eqz

variable {A B : SObj} (u v : (SynCat T).Hom A B)

def eqzF : GFm := .conj A.φ (exN B.n (.conj u.1 v.1))

theorem fv_eqzF : FVg A.n (eqzF T u v) :=
  ⟨A.fv, fv_exN B.n ⟨by rw [Nat.add_comm A.n B.n]; exact u.2.1, by rw [Nat.add_comm A.n B.n]; exact v.2.1⟩⟩

def eqzW : (SynCat T).Hom (subO A (eqzF T u v) (fv_eqzF T u v)) A :=
  inclH T A _ _ (fun _ _ _ h => h.1)

/-- moving an arrow's value along a local common witness -/
theorem move_val (a b : (SynCat T).Hom A B) (Φ : GFm) (N : SModel T) {c : N.D.Ob} (σ : Nat → (N.M.P.obj c).car)
    (hex : force N.K N.M c σ (exN B.n Φ))
    (hΦ : ∀ {d : N.D.Ob} (V : Nat → (N.M.P.obj d).car), force N.K N.M d V Φ → force N.K N.M d V a.1 ∧ force N.K N.M d V b.1)
    (ys : List (N.M.P.obj c).car) (hyl : lenG ys = B.n) (ha : force N.K N.M c (extLV N.M σ ys) a.1) :
    force N.K N.M c (extLV N.M σ ys) b.1 := by
  refine force_local N.K N.M N.closed _ _ _ (exN_wit N.K N.M _ B.n σ hex) (fun d g ⟨ws, hwl, fw⟩ => ?_)
  have hyk : lenG (lmapG (N.M.P.map g) ys) = B.n := (len_lmapG _ ys).trans hyl
  have ha' := force_resp N.K N.M _ (res_block N.M g σ ys) (force_stable N.K N.M _ g _ ha)
  have fn := a.2.2.2.2 N d (resV N.M g σ) ws _ hwl hyk (hΦ _ fw).1 ha'
  refine force_resp N.K N.M _ (fun n => (N.M.P.obj d).symm (res_block N.M g σ ys n)) ?_
  exact force_agree N.K N.M _ (B.n + A.n) b.2.1
    (agree_blocks N.M _ _ _ _ B.n A.n hwl hyk fn (fun _ _ => (N.M.P.obj d).refl _)) (hΦ _ fw).2

theorem eqz_heq : (SynCat T).heq ((SynCat T).comp (eqzW T u v) u) ((SynCat T).comp (eqzW T u v) v) :=
  fun N _ σ ys hyl =>
    (comp_incl_g T A _ _ _ u N σ ys hyl).trans (Iff.trans
      ⟨fun ⟨hE, hu⟩ => ⟨hE, move_val T u v _ N σ hE.2 (fun _ h => h) ys hyl hu⟩,
       fun ⟨hE, hv⟩ => ⟨hE, move_val T v u _ N σ hE.2 (fun _ h => ⟨h.2, h.1⟩) ys hyl hv⟩⟩
      (comp_incl_g T A _ _ _ v N σ ys hyl).symm)

end Eqz

section FNe

variable {T} (N : SModel T) (Kc : CP.Classical') (hI : Inh N)

theorem fn_eqz {A B : SObj} (u v : (SynCat T).Hom A B) {c : N.D.Ob} (x : ((FP N A).obj c).car)
    (h : ((FP N B).obj c).eqv ((FMap N Kc hI u.2).app c x) ((FMap N Kc hI v.2).app c x)) :
    N.K.cov (EqzS N.K (FN N Kc hI) u v x) :=
  cov_mono N.K (N.K.top c) (fun d g _ => by
    let xg := (FP N A).map g x
    have hg : ((FP N B).obj d).eqv ((FMap N Kc hI u.2).app d xg) ((FMap N Kc hI v.2).app d xg) :=
      ((FP N B).obj d).trans ((FMap N Kc hI u.2).nat g x) (((FP N B).obj d).trans ((FP N B).map_eqv g h)
        (((FP N B).obj d).symm ((FMap N Kc hI v.2).nat g x)))
    have sat : SatT N (subO A (eqzF T u v) (fv_eqzF T u v)) xg.1 := fun d' f ρ => by
      let σ := tv N ρ (resT N f xg.1)
      let Y := resT N f ((FMap N Kc hI u.2).app d xg).1
      have ru := fmap_rel N Kc hI u.2 xg d' f ρ
      have rv := relT_resp N v.1 (fun _ _ => (N.M.P.obj d).refl _) (fun i hi => (N.M.P.obj d).symm (hg i hi))
        (fmap_rel N Kc hI v.2 xg) d' f ρ
      exact ⟨xg.2 d' f ρ, exN_of N.K N.M _ B.n σ _ (len_witL N.M _ B.n)
        ⟨force_eqval N.K N.M (fun j => (tv_list N σ Y j).symm) _ ru,
         force_eqval N.K N.M (fun j => (tv_list N σ Y j).symm) _ rv⟩⟩
    let z : ((FP N (subO A (eqzF T u v) (fv_eqzF T u v))).obj d).car := ⟨xg.1, sat⟩
    exact ⟨_, eqzW T u v, z, eqz_heq T u v,
      relT_uniq N hI (eqzW T u v).2 (fmap_rel N Kc hI (eqzW T u v).2 z) (id_rel N _ z)⟩)

theorem fn_flat : FlatF N.K (FN N Kc hI) :=
  ⟨fn_ne N Kc hI, fun {A B} _ x y => fn_pair N Kc hI A B x y, fun u v _ x h => fn_eqz N Kc hI u v x h⟩

end FNe

end Gt

end Found

#print axioms Found.Gt.EqzS
#print axioms Found.Gt.comp_incl_g
#print axioms Found.Gt.move_val
#print axioms Found.Gt.eqz_heq
#print axioms Found.Gt.fn_eqz
#print axioms Found.Gt.fn_flat
#print axioms Found.Gt.fv_eqzF
