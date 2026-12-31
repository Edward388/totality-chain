/-
  T194 (classifying topos), part 18. found/Gt18 — composition of syntactic
  arrows respects equality of arrows and is associative; the syntactic
  category C_T of a geometric theory.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt17

namespace Found

namespace Gt

open Sh

variable (T : Seq → Prop) {X Y Z : SObj}

theorem comp_resp_dir {θ θ' η η' : GFm} (hη : IsArr T Y Z η) (hη' : IsArr T Y Z η')
    (eθ : ArrEq T Y θ θ') (eη : ArrEq T Z η η') :
    ∀ (N : SModel T) c (ρ : Nat → (N.M.P.obj c).car) zs, lenG zs = Z.n →
      force N.K N.M c (extLV N.M ρ zs) (compF Y.n Z.n θ η) → force N.K N.M c (extLV N.M ρ zs) (compF Y.n Z.n θ' η') := by
  intro N c ρ zs hl hf
  have W := exN_wit N.K N.M (bodyF Y.n Z.n θ η) Y.n _ hf
  refine exN_local N.K N.M N.closed _ Y.n _ (cov_mono N.K W (fun d g ⟨ys, hyl, fb⟩ => ⟨ys, hyl, ?_⟩))
  have b := body_at T (Y := Y) (Z := Z) N hη.1 g ρ zs hl ys hyl fb
  have hzl : lenG (lmapG (N.M.P.map g) zs) = Z.n := (len_lmapG _ zs).trans hl
  have b' := (force_body N.K N.M θ' η' Y.n Z.n hη'.1 (resV N.M g ρ) _ ys hyl hzl).2
    ⟨(eθ N d _ ys hyl).1 b.1, (eη N d _ _ hzl).1 b.2⟩
  exact force_resp N.K N.M _ (extLV_eqv N.M (fun n => (N.M.P.obj d).symm (res_block N.M g ρ zs n)) ys) b'

theorem comp_resp_arr {θ θ' η η' : GFm} (hη : IsArr T Y Z η) (hη' : IsArr T Y Z η')
    (eθ : ArrEq T Y θ θ') (eη : ArrEq T Z η η') : ArrEq T Z (compF Y.n Z.n θ η) (compF Y.n Z.n θ' η') :=
  fun N c ρ zs hl => ⟨comp_resp_dir T hη hη' eθ eη N c ρ zs hl,
    comp_resp_dir T hη' hη (fun N c ρ ys h => (eθ N c ρ ys h).symm) (fun N c ρ ys h => (eη N c ρ ys h).symm) N c ρ zs hl⟩

section Assoc

variable {V : SObj} {θ η ξ : GFm} (hθ : IsArr T X Y θ) (hη : IsArr T Y Z η) (hξ : IsArr T Z V ξ)

/-- agreement of two valuations below l + k sharing the newest l values and the next k values -/
theorem agree2 {D : ECat.{0, 0}} (M : @GStr D) {c : D.Ob} (A B : Nat → (M.P.obj c).car) (zs vs : List (M.P.obj c).car)
    (l : Nat) (hv : lenG vs = l) (hk : ∀ j, j < lenG zs → extLV M A zs j = extLV M B zs j) :
    ∀ j, j < l + lenG zs → (M.P.obj c).eqv (extLV M (extLV M A zs) vs j) (extLV M (extLV M B zs) vs j) := fun j hj =>
  match Nat.decLt j l with
  | isTrue h => by
    rw [extLV_lt M (extLV M A zs) (extLV M B zs) vs j (by rw [hv]; exact h)]
    exact (M.P.obj c).refl _
  | isFalse h => match not_lt_split h with
    | ⟨j', e⟩ => by
      subst e
      rw [shift_val M _ vs l hv j', shift_val M _ vs l hv j', hk j' (Nat.lt_of_add_lt_add_right
        (by rw [Nat.add_comm l (lenG zs)] at hj; exact hj))]
      exact (M.P.obj c).refl _

include hη hξ in
theorem assoc_lr : ∀ (N : SModel T) c (ρ : Nat → (N.M.P.obj c).car) vs, lenG vs = V.n →
    force N.K N.M c (extLV N.M ρ vs) (compF Z.n V.n (compF Y.n Z.n θ η) ξ) →
    force N.K N.M c (extLV N.M ρ vs) (compF Y.n V.n θ (compF Z.n V.n η ξ)) := by
  intro N c ρ vs hl hL
  have hηξ := comp_arr T hη hξ
  have W1 := exN_wit N.K N.M (bodyF Z.n V.n (compF Y.n Z.n θ η) ξ) Z.n _ hL
  refine force_local N.K N.M N.closed _ _ _ W1 (fun d g ⟨zs, hzl, fb⟩ => ?_)
  have b1 := body_at T (Y := Z) (Z := V) (θ := compF Y.n Z.n θ η) (η := ξ) N hξ.1 g ρ vs hl zs hzl fb
  have hvg : lenG (lmapG (N.M.P.map g) vs) = V.n := (len_lmapG _ vs).trans hl
  refine force_resp N.K N.M _ (fun n => (N.M.P.obj d).symm (res_block N.M g ρ vs n)) ?_
  have W2 := exN_wit N.K N.M (bodyF Y.n Z.n θ η) Y.n _ b1.1
  refine exN_local N.K N.M N.closed _ Y.n _ (cov_mono N.K W2 (fun e h ⟨ys, hyl, fb2⟩ => ⟨ys, hyl, ?_⟩))
  have b2 := body_at T (Y := Y) (Z := Z) (θ := θ) (η := η) N hη.1 h (resV N.M g ρ) zs hzl ys hyl fb2
  have hzh : lenG (lmapG (N.M.P.map h) zs) = Z.n := (len_lmapG _ zs).trans hzl
  have hvh : lenG (lmapG (N.M.P.map h) (lmapG (N.M.P.map g) vs)) = V.n := (len_lmapG _ _).trans hvg
  let ρh := resV N.M h (resV N.M g ρ)
  -- ξ restricted to the stage
  have ξ1 := force_resp N.K N.M ξ (fun n => (N.M.P.obj e).trans (res_block N.M h _ _ n)
      (extLV_eqv N.M (res_block N.M h (resV N.M g ρ) zs) _ n))
    (force_stable N.K N.M ξ h _ b1.2)
  have ξ2 : force N.K N.M e (extLV N.M (extLV N.M (extLV N.M ρh ys) (lmapG (N.M.P.map h) zs))
      (lmapG (N.M.P.map h) (lmapG (N.M.P.map g) vs))) ξ := by
    refine force_agree N.K N.M ξ (V.n + Z.n) hξ.1 ?_ ξ1
    have q := agree2 N.M ρh (extLV N.M ρh ys) (lmapG (N.M.P.map h) zs) _ V.n hvh
      (fun j hj => extLV_lt N.M _ _ _ j hj)
    rw [hzh] at q
    exact q
  have cηξ := exN_of N.K N.M _ Z.n _ _ hzh ((force_body N.K N.M η ξ Z.n V.n hξ.1 (extLV N.M ρh ys) _ _ hzh hvh).2
    ⟨b2.2, ξ2⟩)
  have bR := (force_body N.K N.M θ (compF Z.n V.n η ξ) Y.n V.n hηξ.1 ρh _ ys hyl hvh).2 ⟨b2.1, cηξ⟩
  exact force_resp N.K N.M _ (extLV_eqv N.M (fun n => (N.M.P.obj e).symm
    (res_block N.M h (resV N.M g ρ) (lmapG (N.M.P.map g) vs) n)) ys) bR

include hη hξ in
theorem assoc_rl : ∀ (N : SModel T) c (ρ : Nat → (N.M.P.obj c).car) vs, lenG vs = V.n →
    force N.K N.M c (extLV N.M ρ vs) (compF Y.n V.n θ (compF Z.n V.n η ξ)) →
    force N.K N.M c (extLV N.M ρ vs) (compF Z.n V.n (compF Y.n Z.n θ η) ξ) := by
  intro N c ρ vs hl hR
  have hηξ := comp_arr T hη hξ
  have W1 := exN_wit N.K N.M (bodyF Y.n V.n θ (compF Z.n V.n η ξ)) Y.n _ hR
  refine force_local N.K N.M N.closed _ _ _ W1 (fun d g ⟨ys, hyl, fb⟩ => ?_)
  have b1 := body_at T (Y := Y) (Z := V) (θ := θ) (η := compF Z.n V.n η ξ) N hηξ.1 g ρ vs hl ys hyl fb
  have hvg : lenG (lmapG (N.M.P.map g) vs) = V.n := (len_lmapG _ vs).trans hl
  refine force_resp N.K N.M _ (fun n => (N.M.P.obj d).symm (res_block N.M g ρ vs n)) ?_
  let B := extLV N.M (resV N.M g ρ) ys
  have W2 := exN_wit N.K N.M (bodyF Z.n V.n η ξ) Z.n _ b1.2
  refine exN_local N.K N.M N.closed _ Z.n _ (cov_mono N.K W2 (fun e h ⟨zs, hzl, fb2⟩ => ⟨zs, hzl, ?_⟩))
  have b2 := body_at T (Y := Z) (Z := V) (θ := η) (η := ξ) N hξ.1 h B _ hvg zs hzl fb2
  have hyh : lenG (lmapG (N.M.P.map h) ys) = Y.n := (len_lmapG _ ys).trans hyl
  have hvh : lenG (lmapG (N.M.P.map h) (lmapG (N.M.P.map g) vs)) = V.n := (len_lmapG _ _).trans hvg
  let ρh := resV N.M h (resV N.M g ρ)
  have θ1 : force N.K N.M e (extLV N.M ρh (lmapG (N.M.P.map h) ys)) θ :=
    force_resp N.K N.M θ (res_block N.M h (resV N.M g ρ) ys) (force_stable N.K N.M θ h _ b1.1)
  have η1 : force N.K N.M e (extLV N.M (extLV N.M ρh (lmapG (N.M.P.map h) ys)) zs) η :=
    force_resp N.K N.M η (extLV_eqv N.M (res_block N.M h (resV N.M g ρ) ys) zs) b2.1
  have cθη := exN_of N.K N.M _ Y.n _ _ hyh ((force_body N.K N.M θ η Y.n Z.n hη.1 ρh zs _ hyh hzl).2 ⟨θ1, η1⟩)
  have ξ1 : force N.K N.M e (extLV N.M (extLV N.M ρh zs) (lmapG (N.M.P.map h) (lmapG (N.M.P.map g) vs))) ξ := by
    refine force_agree N.K N.M ξ (V.n + Z.n) hξ.1 ?_ b2.2
    have q := agree2 N.M (resV N.M h B) ρh zs _ V.n hvh (fun j hj => extLV_lt N.M _ _ _ j hj)
    rw [hzl] at q
    exact q
  have bL := (force_body N.K N.M (compF Y.n Z.n θ η) ξ Z.n V.n hξ.1 ρh _ zs hzl hvh).2 ⟨cθη, ξ1⟩
  exact force_resp N.K N.M _ (extLV_eqv N.M (fun n => (N.M.P.obj e).symm
    (res_block N.M h (resV N.M g ρ) (lmapG (N.M.P.map g) vs) n)) zs) bL

include hη hξ in
theorem assoc_arr : ArrEq T V (compF Z.n V.n (compF Y.n Z.n θ η) ξ) (compF Y.n V.n θ (compF Z.n V.n η ξ)) :=
  fun N c ρ vs hl => ⟨assoc_lr T hη hξ N c ρ vs hl, assoc_rl T hη hξ N c ρ vs hl⟩

end Assoc

/-- the syntactic category of T -/
def SynCat : ECat.{0, 0} where
  Ob := SObj
  Hom A B := {θ : GFm // IsArr T A B θ}
  heq {_ B} f g := ArrEq T B f.1 g.1
  hrefl _ _ _ _ _ _ := Iff.rfl
  hsymm h N c ρ ys hl := (h N c ρ ys hl).symm
  htrans h k N c ρ ys hl := (h N c ρ ys hl).trans (k N c ρ ys hl)
  id A := ⟨idF A, id_arr T A⟩
  comp {_ B C} f g := ⟨compF B.n C.n f.1 g.1, comp_arr T f.2 g.2⟩
  comp_resp {_ _ _} {_ _ g g'} h k := comp_resp_arr T g.2 g'.2 h k
  id_comp f := id_comp_arr T f.2
  comp_id f := comp_id_arr T f.2
  assoc _ g h := assoc_arr T g.2 h.2

end Gt

end Found

#print axioms Found.Gt.comp_resp_arr
#print axioms Found.Gt.assoc_lr
#print axioms Found.Gt.assoc_rl
#print axioms Found.Gt.assoc_arr
#print axioms Found.Gt.SynCat
#print axioms Found.Gt.comp_resp_dir
#print axioms Found.Gt.agree2
