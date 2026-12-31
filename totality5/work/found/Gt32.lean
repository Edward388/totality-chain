/-
  T194 (classifying topos), part 32. found/Gt32 — the glued arrow is an
  amalgamation: F_n ; glT ≡ m_n for every member of the covering family.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt31

namespace Found

namespace Gt

open Sh

variable (T : Seq → Prop) {A X : SObj} (F : CFam T A) (mx : (n : Nat) → (SynCat T).Hom (F.B n) X)

theorem fv_glT : FVg (X.n + A.n) (glT T F mx) :=
  fv_glF A X F.B _ _ (fun n => (F.u n).2.1) (fun n => (mx n).2.1)

/-- m_n implies the composite F_n ; glT -/
theorem glT_amalg_r (n : Nat) (N : SModel T) {c : N.D.Ob} (ρ : Nat → (N.M.P.obj c).car)
    (zs : List (N.M.P.obj c).car) (hl : lenG zs = X.n) (hm : force N.K N.M c (extLV N.M ρ zs) (mx n).1) :
    force N.K N.M c (extLV N.M ρ zs) (compF A.n X.n (F.u n).1 (glT T F mx)) := by
  have hB := ((mx n).2.2.1 N c ρ zs hl hm).1
  refine force_local N.K N.M N.closed _ _ _ (exN_wit N.K N.M _ A.n ρ ((F.u n).2.2.2.1 N c ρ hB))
    (fun d g ⟨ys, hyl, fF⟩ => ?_)
  let ρd := resV N.M g ρ
  let zsd := lmapG (N.M.P.map g) zs
  have hzl : lenG zsd = X.n := (len_lmapG _ zs).trans hl
  refine force_resp N.K N.M _ (fun i => (N.M.P.obj d).symm (res_block N.M g ρ zs i)) ?_
  have hA := ((F.u n).2.2.1 N d ρd ys hyl fF).2
  let xs := witL N.M ρd (F.B n).n
  have hxl : lenG xs = (F.B n).n := len_witL N.M ρd _
  have Fp : force N.K N.M d (extLV N.M (extLV N.M (extLV N.M ρd ys) xs) (witL N.M (extLV N.M ρd ys) A.n)) (F.u n).1 :=
    force_agree N.K N.M _ (A.n + (F.B n).n) (F.u n).2.1
      (agree_blocks N.M _ _ _ _ A.n (F.B n).n hyl (len_witL N.M _ A.n)
        (fun i hi => by rw [witL_val N.M _ A.n _ i hi]; exact (N.M.P.obj d).refl _)
        (fun j hj => by rw [witL_val N.M ρd _ _ j hj]; exact (N.M.P.obj d).refl _)) fF
  have hm' := force_resp N.K N.M _ (res_block N.M g ρ zs) (force_stable N.K N.M _ g _ hm)
  have Mp : force N.K N.M d (extLV N.M (extLV N.M (extLV N.M ρd ys) xs) zsd) (mx n).1 :=
    force_agree N.K N.M _ (X.n + (F.B n).n) (mx n).2.1
      (agree_blocks N.M _ _ _ _ X.n (F.B n).n hzl hzl
        (fun i hi => by
          rw [extLV_lt N.M ρd (extLV N.M (extLV N.M ρd ys) xs) zsd i (by rw [hzl]; exact hi)]
          exact (N.M.P.obj d).refl _)
        (fun j hj => by rw [witL_val N.M ρd _ _ j hj]; exact (N.M.P.obj d).refl _)) hm'
  have D : force N.K N.M d (extLV N.M (extLV N.M ρd ys) zsd)
      (exN (F.B n).n (bodyG A X F.B (fun n => (F.u n).1) (fun n => (mx n).1) n)) :=
    exN_of N.K N.M _ _ _ xs hxl ((disj_iff N.K N.M A.n (F.B n).n X.n _ _ (F.u n).2.1 (mx n).2.1 _ zsd xs hzl hxl).2 ⟨Fp, Mp⟩)
  have G : force N.K N.M d (extLV N.M (extLV N.M ρd ys) zsd) (glT T F mx) :=
    ⟨(force_ren N.K N.M A.φ _ _).2 (force_eqval N.K N.M (fun i => (shift_val N.M _ zsd X.n hzl i).symm) A.φ hA),
     ⟨maxS d, N.K.top d, fun _ f _ => ⟨n, force_stable N.K N.M _ f _ D⟩⟩⟩
  exact exN_of N.K N.M _ A.n _ ys hyl
    ((force_body N.K N.M (F.u n).1 (glT T F mx) A.n X.n (fv_glT T F mx) ρd zsd ys hyl hzl).2 ⟨fF, G⟩)

/-- the composite F_n ; glT implies m_n -/
theorem glT_amalg_l (hc : CmpG T F mx) (n : Nat) (N : SModel T) {c : N.D.Ob} (ρ : Nat → (N.M.P.obj c).car)
    (zs : List (N.M.P.obj c).car) (hl : lenG zs = X.n)
    (hcomp : force N.K N.M c (extLV N.M ρ zs) (compF A.n X.n (F.u n).1 (glT T F mx))) :
    force N.K N.M c (extLV N.M ρ zs) (mx n).1 := by
  refine force_local N.K N.M N.closed _ _ _ (exN_wit N.K N.M _ A.n _ hcomp) (fun d g ⟨ys, hyl, fb⟩ => ?_)
  have b := body_at T (Y := A) (Z := X) N (fv_glT T F mx) g ρ zs hl ys hyl fb
  let ρd := resV N.M g ρ
  let zsd := lmapG (N.M.P.map g) zs
  have hzl : lenG zsd = X.n := (len_lmapG _ zs).trans hl
  refine force_resp N.K N.M _ (fun i => (N.M.P.obj d).symm (res_block N.M g ρ zs i)) ?_
  let W := extLV N.M (extLV N.M ρd ys) zsd
  have hB := ((F.u n).2.2.1 N d ρd ys hyl b.1).1
  refine force_local N.K N.M N.closed _ _ _ (cov_meet N.K (cov_decS N.K N.M A X F.B _ _ W b.2)
    (exN_wit N.K N.M _ X.n ρd ((mx n).2.2.2.1 N d ρd hB)))
    (fun e h ⟨⟨k, xs', hxl', hb'⟩, ⟨zs2, hzl2, hm2⟩⟩ => ?_)
  let W' := resV N.M h W
  have dk := (disj_at N.K N.M A.n (F.B k).n X.n _ _ (F.u k).2.1 (mx k).2.1 W' xs' hxl').1 hb'
  let ρ' : Nat → (N.M.P.obj e).car := fun j => W' (j + X.n)
  have eρ : ∀ j, ρ' j = N.M.P.map h (extLV N.M ρd ys j) := fun j => by
    have w : W (j + X.n) = extLV N.M ρd ys j := shift_val N.M _ zsd X.n hzl j
    show N.M.P.map h (W (j + X.n)) = _
    rw [w]
  let xs := witL N.M (resV N.M h ρd) (F.B n).n
  have hxl : lenG xs = (F.B n).n := len_witL N.M _ _
  have fF' := force_resp N.K N.M _ (res_block N.M h ρd ys) (force_stable N.K N.M _ h _ b.1)
  have Fn : force N.K N.M e (extLV N.M (extLV N.M ρ' xs) (witL N.M ρ' A.n)) (F.u n).1 :=
    force_agree N.K N.M _ (A.n + (F.B n).n) (F.u n).2.1
      (agree_blocks N.M _ _ _ _ A.n (F.B n).n ((len_lmapG _ ys).trans hyl) (len_witL N.M _ A.n)
        (fun i hi => by
          rw [witL_val N.M ρ' A.n _ i hi, eρ i]
          exact (N.M.P.obj e).symm (res_block N.M h ρd ys i))
        (fun j hj => by rw [witL_val N.M _ _ ρ' j hj]; exact (N.M.P.obj e).refl _)) fF'
  have Mn : force N.K N.M e (extLV N.M (extLV N.M ρ' xs) zs2) (mx n).1 :=
    force_agree N.K N.M _ (X.n + (F.B n).n) (mx n).2.1
      (agree_blocks N.M _ _ _ _ X.n (F.B n).n hzl2 hzl2
        (fun i hi => by
          rw [extLV_lt N.M (resV N.M h ρd) (extLV N.M ρ' xs) zs2 i (by rw [hzl2]; exact hi)]
          exact (N.M.P.obj e).refl _)
        (fun j hj => by rw [witL_val N.M _ _ ρ' j hj]; exact (N.M.P.obj e).refl _)) hm2
  have r := hc n k N e ρ' xs xs' zs2 (witL N.M W' X.n) hxl hxl' hzl2 (len_witL N.M W' X.n) Fn dk.1 Mn dk.2
  refine force_resp N.K N.M _ (fun i => (N.M.P.obj e).symm (res_block N.M h ρd zsd i)) ?_
  refine force_agree N.K N.M _ (X.n + (F.B n).n) (mx n).2.1
    (agree_blocks N.M _ _ _ _ X.n (F.B n).n hzl2 ((len_lmapG _ zsd).trans hzl) (fun i hi => ?_)
      (fun j _ => (N.M.P.obj e).refl _)) hm2
  have q := r i hi
  rw [extLV_lt N.M ρ' (resV N.M h ρd) zs2 i (by rw [hzl2]; exact hi), witL_val N.M W' X.n ρ' i hi] at q
  have wi : W i = extLV N.M ρd zsd i := extLV_lt N.M (extLV N.M ρd ys) ρd zsd i (by rw [hzl]; exact hi)
  have q' : (N.M.P.obj e).eqv (extLV N.M (resV N.M h ρd) zs2 i) (N.M.P.map h (extLV N.M ρd zsd i)) := by
    rw [← wi]; exact q
  exact (N.M.P.obj e).trans q' (res_block N.M h ρd zsd i)

theorem glT_amalg (hc : CmpG T F mx) (n : Nat) :
    ArrEq T X (compF A.n X.n (F.u n).1 (glT T F mx)) (mx n).1 :=
  fun N _ ρ zs hl => ⟨glT_amalg_l T F mx hc n N ρ zs hl, glT_amalg_r T F mx n N ρ zs hl⟩

end Gt

end Found

#print axioms Found.Gt.glT_amalg_r
#print axioms Found.Gt.glT_amalg_l
#print axioms Found.Gt.glT_amalg
#print axioms Found.Gt.fv_glT
