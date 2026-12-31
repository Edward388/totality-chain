/-
  T194 (classifying topos), part 16. found/Gt16 — the composite of two
  syntactic arrows is an arrow: its free variables are in range; it implies
  the source and target formulas (locally, then by local character); the
  source formula implies ∃z̄ of it (composing local witnesses); and it is
  single-valued (locally by single-valuedness of θ and η, then by
  separatedness of the carrier).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt15

namespace Found

namespace Gt

open Sh

theorem fv_exN : (m : Nat) → ∀ {k : Nat} {φ : GFm}, FVg (k + m) φ → FVg k (exN m φ)
  | 0, _, _, h => h
  | m + 1, k, φ, h => by
    show FVg (k + 1) (exN m φ)
    apply fv_exN m
    rw [Nat.add_right_comm k 1 m]
    exact h

variable {C : ECat.{0, 0}} (J : GTop C) (M : @GStr C)

/-- restriction of a block valuation -/
theorem res_block {c d : C.Ob} (g : C.Hom d c) (ρ : Nat → (M.P.obj c).car) (ys : List (M.P.obj c).car) :
    ∀ n, (M.P.obj d).eqv (resV M g (extLV M ρ ys) n) (extLV M (resV M g ρ) (lmapG (M.P.map g) ys) n) :=
  res_extLV M g ρ ys

section Comp

variable (T : Seq → Prop) {X Y Z : SObj} {θ η : GFm}

def bodyF (m k : Nat) (θ η : GFm) : GFm := .conj (renG (σθ m k) θ) (renG (ση m k) η)

/-- unpacking the body at a restricted stage -/
theorem body_at (N : SModel T) (hη : FVg (Z.n + Y.n) η) {c d : N.D.Ob} (g : N.D.Hom d c)
    (ρ : Nat → (N.M.P.obj c).car) (zs : List (N.M.P.obj c).car) (hk : lenG zs = Z.n)
    (ys : List (N.M.P.obj d).car) (hl : lenG ys = Y.n)
    (fb : force N.K N.M d (extLV N.M (resV N.M g (extLV N.M ρ zs)) ys) (bodyF Y.n Z.n θ η)) :
    force N.K N.M d (extLV N.M (resV N.M g ρ) ys) θ ∧
      force N.K N.M d (extLV N.M (extLV N.M (resV N.M g ρ) ys) (lmapG (N.M.P.map g) zs)) η := by
  have fb' := force_resp N.K N.M _ (extLV_eqv N.M (res_block N.M g ρ zs) ys) fb
  exact (force_body N.K N.M θ η Y.n Z.n hη (resV N.M g ρ) (lmapG (N.M.P.map g) zs) ys hl
    ((len_lmapG _ zs).trans hk)).1 fb'

theorem comp_a (hθ : IsArr T X Y θ) (hη : IsArr T Y Z η) : ∀ (N : SModel T) c (ρ : Nat → (N.M.P.obj c).car) zs,
    lenG zs = Z.n → force N.K N.M c (extLV N.M ρ zs) (compF Y.n Z.n θ η) →
    force N.K N.M c ρ X.φ ∧ force N.K N.M c (extLV N.M ρ zs) Z.φ := by
  intro N c ρ zs hk hf
  have W := exN_wit N.K N.M (bodyF Y.n Z.n θ η) Y.n (extLV N.M ρ zs) hf
  refine ⟨force_local N.K N.M N.closed X.φ ρ _ W (fun d g ⟨ys, hl, fb⟩ => ?_),
    force_local N.K N.M N.closed Z.φ (extLV N.M ρ zs) _ W (fun d g ⟨ys, hl, fb⟩ => ?_)⟩
  · exact (hθ.2.1 N d (resV N.M g ρ) ys hl (body_at T N hη.1 g ρ zs hk ys hl fb).1).1
  · have hz := (hη.2.1 N d (extLV N.M (resV N.M g ρ) ys) (lmapG (N.M.P.map g) zs) ((len_lmapG _ zs).trans hk)
      (body_at T N hη.1 g ρ zs hk ys hl fb).2).2
    refine force_agree N.K N.M Z.φ Z.n Z.fv (fun i hi => ?_) hz
    rw [extLV_lt N.M _ (resV N.M g ρ) _ i (by rw [len_lmapG, hk]; exact hi)]
    exact (N.M.P.obj d).symm (res_block N.M g ρ zs i)

theorem comp_b (hθ : IsArr T X Y θ) (hη : IsArr T Y Z η) : ∀ (N : SModel T) c (ρ : Nat → (N.M.P.obj c).car),
    force N.K N.M c ρ X.φ → force N.K N.M c ρ (exN Z.n (compF Y.n Z.n θ η)) := by
  intro N c ρ hφ
  have W1 := exN_wit N.K N.M θ Y.n ρ (hθ.2.2.1 N c ρ hφ)
  refine force_local N.K N.M N.closed _ ρ _ W1 (fun d g ⟨ys, hl, fθ⟩ => ?_)
  have hψ := (hθ.2.1 N d (resV N.M g ρ) ys hl fθ).2
  have W2 := exN_wit N.K N.M η Z.n (extLV N.M (resV N.M g ρ) ys) (hη.2.2.1 N d _ hψ)
  refine force_local N.K N.M N.closed _ (resV N.M g ρ) _ W2 (fun e h ⟨zs, hz, fη⟩ => ?_)
  have hl' : lenG (lmapG (N.M.P.map h) ys) = Y.n := (len_lmapG _ ys).trans hl
  have η' := force_resp N.K N.M η (extLV_eqv N.M (res_block N.M h (resV N.M g ρ) ys) zs) fη
  have θ' := force_resp N.K N.M θ (res_block N.M h (resV N.M g ρ) ys) (force_stable N.K N.M θ h _ fθ)
  have hb := (force_body N.K N.M θ η Y.n Z.n hη.1 (resV N.M h (resV N.M g ρ)) zs _ hl' hz).2 ⟨θ', η'⟩
  exact exN_of N.K N.M _ Z.n _ zs hz (exN_of N.K N.M _ Y.n _ _ hl' hb)

theorem comp_c (hθ : IsArr T X Y θ) (hη : IsArr T Y Z η) : ∀ (N : SModel T) c (ρ : Nat → (N.M.P.obj c).car) zs zs',
    lenG zs = Z.n → lenG zs' = Z.n → force N.K N.M c (extLV N.M ρ zs) (compF Y.n Z.n θ η) →
    force N.K N.M c (extLV N.M ρ zs') (compF Y.n Z.n θ η) →
    ∀ i, i < Z.n → (N.M.P.obj c).eqv (extLV N.M ρ zs i) (extLV N.M ρ zs' i) := by
  intro N c ρ zs zs' hk hk' hf hf' i hi
  have W1 := exN_wit N.K N.M (bodyF Y.n Z.n θ η) Y.n _ hf
  have W2 := exN_wit N.K N.M (bodyF Y.n Z.n θ η) Y.n _ hf'
  refine N.closed.sep c _ (cov_meet N.K W1 W2) _ _ (fun d g ⟨⟨ys, hl, fb⟩, ⟨ys', hl', fb'⟩⟩ => ?_)
  have b1 := body_at T N hη.1 g ρ zs hk ys hl fb
  have b2 := body_at T N hη.1 g ρ zs' hk' ys' hl' fb'
  have ey := hθ.2.2.2 N d (resV N.M g ρ) ys ys' hl hl' b1.1 b2.1
  have hzk : lenG (lmapG (N.M.P.map g) zs) = Z.n := (len_lmapG _ zs).trans hk
  have hzk' : lenG (lmapG (N.M.P.map g) zs') = Z.n := (len_lmapG _ zs').trans hk'
  -- move the second η to the source ys
  have η2 : force N.K N.M d (extLV N.M (extLV N.M (resV N.M g ρ) ys) (lmapG (N.M.P.map g) zs')) η := by
    refine force_agree N.K N.M η (Z.n + Y.n) hη.1 (fun j hj => ?_) b2.2
    exact match Nat.decLt j Z.n with
    | isTrue h => by
      rw [extLV_lt N.M _ (extLV N.M (resV N.M g ρ) ys) _ j (by rw [hzk']; exact h)]
      exact (N.M.P.obj d).refl _
    | isFalse h => match not_lt_split h with
      | ⟨j', e⟩ => by
        subst e
        rw [shift_val N.M _ _ Z.n hzk' j', shift_val N.M _ _ Z.n hzk' j']
        exact (N.M.P.obj d).symm (ey j' (Nat.lt_of_add_lt_add_right (by rw [Nat.add_comm Z.n Y.n] at hj; exact hj)))
  have ez := hη.2.2.2 N d (extLV N.M (resV N.M g ρ) ys) _ _ hzk hzk' b1.2 η2 i hi
  refine (N.M.P.obj d).trans (res_block N.M g ρ zs i) ((N.M.P.obj d).trans ?_ ((N.M.P.obj d).symm (res_block N.M g ρ zs' i)))
  rw [extLV_lt N.M (resV N.M g ρ) (extLV N.M (resV N.M g ρ) ys) _ i (by rw [hzk]; exact hi),
    extLV_lt N.M (resV N.M g ρ) (extLV N.M (resV N.M g ρ) ys) _ i (by rw [hzk']; exact hi)]
  exact ez

theorem fv_comp (hθ : IsArr T X Y θ) (hη : IsArr T Y Z η) : FVg (Z.n + X.n) (compF Y.n Z.n θ η) := by
  apply fv_exN Y.n
  refine ⟨fv_ren θ (fun i hi => ?_) hθ.1, fv_ren η (fun i hi => ?_) hη.1⟩
  · unfold σθ
    match Nat.decLt i Y.n with
    | isTrue h => exact Nat.lt_of_lt_of_le h (Nat.le_add_left _ _)
    | isFalse h => match not_lt_split h with
      | ⟨j, e⟩ =>
        subst e
        have hj : j < X.n := Nat.lt_of_add_lt_add_right (by rw [Nat.add_comm Y.n X.n] at hi; exact hi)
        show j + Y.n + Z.n < Z.n + X.n + Y.n
        rw [Nat.add_right_comm, Nat.add_comm (j + Z.n) Y.n, Nat.add_comm Z.n X.n, Nat.add_comm (X.n + Z.n) Y.n,
          ← Nat.add_assoc, ← Nat.add_assoc]
        exact Nat.add_lt_add_right (Nat.add_lt_add_left hj Y.n) Z.n
  · unfold ση
    match Nat.decLt i Z.n with
    | isTrue h => exact Nat.add_lt_add_right (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)) Y.n
    | isFalse h => match not_lt_split h with
      | ⟨j, e⟩ =>
        subst e
        show subN (j + Z.n) Z.n < Z.n + X.n + Y.n
        rw [subN_add]
        have hj : j < Y.n := Nat.lt_of_add_lt_add_right (by rw [Nat.add_comm Z.n Y.n] at hi; exact hi)
        exact Nat.lt_of_lt_of_le hj (Nat.le_add_left _ _)

theorem comp_arr (hθ : IsArr T X Y θ) (hη : IsArr T Y Z η) : IsArr T X Z (compF Y.n Z.n θ η) :=
  ⟨fv_comp T hθ hη, comp_a T hθ hη, comp_b T hθ hη, comp_c T hθ hη⟩

end Comp

end Gt

end Found

#print axioms Found.Gt.fv_exN
#print axioms Found.Gt.comp_a
#print axioms Found.Gt.comp_b
#print axioms Found.Gt.comp_c
#print axioms Found.Gt.fv_comp
#print axioms Found.Gt.comp_arr
#print axioms Found.Gt.res_block
#print axioms Found.Gt.body_at
