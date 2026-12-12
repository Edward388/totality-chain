/-
  T194 (classifying topos), part 30. found/Gt30 — the gluing formula of a
  covering family F_n : B_n → A and arrows m_n : B_n → X is typed
  (A.φ and X.φ hold) and total (every element of A has, locally, an image).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt29

namespace Found

namespace Gt

open Sh

variable (T : Seq → Prop) {A X : SObj} (F : CFam T A) (mx : (n : Nat) → (SynCat T).Hom (F.B n) X)

/-- the glued formula -/
def glT : GFm := glF A X F.B (fun n => (F.u n).1) (fun n => (mx n).1)

theorem glT_A (N : SModel T) {c : N.D.Ob} (ρ : Nat → (N.M.P.obj c).car) (ys : List (N.M.P.obj c).car)
    (hl : lenG ys = X.n) (h : force N.K N.M c (extLV N.M ρ ys) (glT T F mx)) : force N.K N.M c ρ A.φ :=
  force_eqval N.K N.M (shift_val N.M ρ ys X.n hl) A.φ ((force_ren N.K N.M A.φ _ _).1 h.1)

theorem glT_X (N : SModel T) {c : N.D.Ob} (ρ : Nat → (N.M.P.obj c).car) (ys : List (N.M.P.obj c).car)
    (h : force N.K N.M c (extLV N.M ρ ys) (glT T F mx)) : force N.K N.M c (extLV N.M ρ ys) X.φ :=
  force_local N.K N.M N.closed X.φ _ _ (cov_decS N.K N.M A X F.B _ _ _ h) (fun d g ⟨n, xs, hl, hb⟩ => by
    let W := resV N.M g (extLV N.M ρ ys)
    have hm := ((disj_at N.K N.M A.n (F.B n).n X.n _ _ (F.u n).2.1 (mx n).2.1 W xs hl).1 hb).2
    have hX := ((mx n).2.2.1 N d _ _ (len_witL N.M W X.n) hm).2
    exact force_agree N.K N.M X.φ X.n X.fv (fun i hi => by
      rw [witL_val N.M W X.n _ i hi]; exact (N.M.P.obj d).refl _) hX)

theorem glT_tot (hcov : ∀ (N : SModel T) c (ρ : Nat → (N.M.P.obj c).car), force N.K N.M c ρ A.φ →
      N.K.cov (hitF T N F ρ))
    (N : SModel T) {c : N.D.Ob} (ρ : Nat → (N.M.P.obj c).car) (hφ : force N.K N.M c ρ A.φ) :
    force N.K N.M c ρ (exN X.n (glT T F mx)) :=
  force_local N.K N.M N.closed _ ρ _ (hcov N c ρ hφ) (fun d g ⟨n, σ, ys, hl, he, hf⟩ => by
    have hB := ((F.u n).2.2.1 N d σ ys hl hf).1
    have hT := (mx n).2.2.2.1 N d σ hB
    refine force_local N.K N.M N.closed _ _ _ (exN_wit N.K N.M _ X.n σ hT) (fun e h ⟨zs, hzl, hm⟩ => ?_)
    let ρe := resV N.M h (resV N.M g ρ)
    let xs := witL N.M (resV N.M h σ) (F.B n).n
    have hxl : lenG xs = (F.B n).n := len_witL N.M _ _
    have hyl : lenG (lmapG (N.M.P.map h) ys) = A.n := (len_lmapG _ ys).trans hl
    have hf' := force_resp N.K N.M _ (res_block N.M h σ ys) (force_stable N.K N.M _ h _ hf)
    have Fp : force N.K N.M e (extLV N.M (extLV N.M ρe xs) (witL N.M ρe A.n)) (F.u n).1 :=
      force_agree N.K N.M _ (A.n + (F.B n).n) (F.u n).2.1
        (agree_blocks N.M _ _ _ _ A.n (F.B n).n hyl (len_witL N.M ρe A.n)
          (fun i hi => by
            rw [witL_val N.M ρe A.n _ i hi]
            exact (N.M.P.obj e).trans ((N.M.P.obj e).symm (res_block N.M h σ ys i))
              (N.M.P.map_eqv h (he i hi)))
          (fun j hj => by rw [witL_val N.M _ _ ρe j hj]; exact (N.M.P.obj e).refl _)) hf'
    have Mp : force N.K N.M e (extLV N.M (extLV N.M ρe xs) zs) (mx n).1 :=
      force_agree N.K N.M _ (X.n + (F.B n).n) (mx n).2.1
        (agree_blocks N.M _ _ _ _ X.n (F.B n).n hzl hzl
          (fun i hi => by
            rw [extLV_lt N.M (resV N.M h σ) (extLV N.M ρe xs) zs i (by rw [hzl]; exact hi)]
            exact (N.M.P.obj e).refl _)
          (fun j hj => by rw [witL_val N.M _ _ ρe j hj]; exact (N.M.P.obj e).refl _)) hm
    have D : force N.K N.M e (extLV N.M ρe zs) (exN (F.B n).n (bodyG A X F.B (fun n => (F.u n).1) (fun n => (mx n).1) n)) :=
      exN_of N.K N.M _ _ _ xs hxl ((disj_iff N.K N.M A.n (F.B n).n X.n _ _ (F.u n).2.1 (mx n).2.1 ρe zs xs hzl hxl).2 ⟨Fp, Mp⟩)
    have hφe := force_stable N.K N.M A.φ h _ (force_stable N.K N.M A.φ g ρ hφ)
    exact exN_of N.K N.M _ X.n ρe zs hzl ⟨(force_ren N.K N.M A.φ _ _).2
      (force_eqval N.K N.M (fun i => (shift_val N.M ρe zs X.n hzl i).symm) A.φ hφe),
      ⟨maxS e, N.K.top e, fun _ f _ => ⟨n, force_stable N.K N.M _ f _ D⟩⟩⟩)

end Gt

end Found

#print axioms Found.Gt.glT_A
#print axioms Found.Gt.glT_X
#print axioms Found.Gt.glT_tot
