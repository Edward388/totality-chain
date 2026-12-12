/-
  T194 (classifying topos), part 21. found/Gt21 — composing a projection
  arrow P → Q (block at o) with an arrow g : Q → A is forcing P.φ and g at
  the block; hence the pullback square π' ; f = π ; θ commutes.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt20

namespace Found

namespace Gt

open Sh

variable (T : Seq → Prop)

theorem comp_proj (P Q A : SObj) (o : Nat) (hb : o + Q.n ≤ P.n)
    (hQ : ∀ (N : SModel T) c (ρ : Nat → (N.M.P.obj c).car), force N.K N.M c ρ P.φ →
      force N.K N.M c (fun i => ρ (i + o)) Q.φ) {g : GFm} (hg : IsArr T Q A g) :
    ∀ (N : SModel T) c (ρ : Nat → (N.M.P.obj c).car) ys, lenG ys = A.n →
      (force N.K N.M c (extLV N.M ρ ys) (compF Q.n A.n (projF P Q.n o) g) ↔
        force N.K N.M c ρ P.φ ∧ force N.K N.M c (extLV N.M (fun i => ρ (i + o)) ys) g) := by
  intro N c ρ ys hl
  have hu := proj_arr T P Q o hb hQ
  constructor
  · intro h
    have W := exN_wit N.K N.M (bodyF Q.n A.n (projF P Q.n o) g) Q.n _ h
    refine ⟨force_local N.K N.M N.closed P.φ ρ _ W (fun d k ⟨zs, hzl, fb⟩ =>
      (hu.2.1 N d _ zs hzl (body_at T (Y := Q) (Z := A) N hg.1 k ρ ys hl zs hzl fb).1).1), ?_⟩
    refine force_local N.K N.M N.closed g _ _ W (fun d k ⟨zs, hzl, fb⟩ => ?_)
    have b := body_at T (Y := Q) (Z := A) N hg.1 k ρ ys hl zs hzl fb
    have eo := (force_eqOff N.K N.M Q.n (Q.n + o) _).1 b.1.2
    have hyl : lenG (lmapG (N.M.P.map k) ys) = A.n := (len_lmapG _ ys).trans hl
    have g1 : force N.K N.M d (extLV N.M (fun i => resV N.M k ρ (i + o)) (lmapG (N.M.P.map k) ys)) g := by
      refine force_agree N.K N.M g (A.n + Q.n) hg.1 (fun j hj => ?_) b.2
      exact match Nat.decLt j A.n with
      | isTrue h => by
        rw [extLV_lt N.M _ (fun i => resV N.M k ρ (i + o)) _ j (by rw [hyl]; exact h)]
        exact (N.M.P.obj d).refl _
      | isFalse h => match not_lt_split h with
        | ⟨j', e⟩ => by
          subst e
          have hj' : j' < Q.n := Nat.lt_of_add_lt_add_right (by rw [Nat.add_comm A.n Q.n] at hj; exact hj)
          rw [shift_val N.M _ _ A.n hyl j', shift_val N.M _ _ A.n hyl j']
          have q := eo j' hj'
          rw [← Nat.add_assoc, Nat.add_right_comm j' Q.n o, shift_val N.M _ zs Q.n hzl (j' + o)] at q
          exact q
    exact force_resp N.K N.M g (fun n => (N.M.P.obj d).symm (res_block N.M k (fun i => ρ (i + o)) ys n)) g1
  · intro ⟨hP, hg'⟩
    have hwl := len_witL N.M (fun i => ρ (i + o)) Q.n
    refine exN_of N.K N.M _ Q.n _ (witL N.M (fun i => ρ (i + o)) Q.n) hwl
      ((force_body N.K N.M (projF P Q.n o) g Q.n A.n hg.1 ρ ys _ hwl hl).2 ⟨⟨?_, ?_⟩, ?_⟩)
    · exact (force_ren N.K N.M P.φ _ _).2 (force_eqval N.K N.M
        (fun i => (shift_val N.M ρ _ Q.n hwl i).symm) P.φ hP)
    · refine (force_eqOff N.K N.M Q.n (Q.n + o) _).2 (fun i hi => ?_)
      rw [witL_val N.M _ Q.n ρ i hi, ← Nat.add_assoc, Nat.add_right_comm i Q.n o, shift_val N.M ρ _ Q.n hwl (i + o)]
      exact (N.M.P.obj c).refl _
    · refine force_agree N.K N.M g (A.n + Q.n) hg.1 (fun j hj => ?_) hg'
      exact match Nat.decLt j A.n with
      | isTrue h => by
        rw [extLV_lt N.M (fun i => ρ (i + o)) (extLV N.M ρ (witL N.M (fun i => ρ (i + o)) Q.n)) ys j (by rw [hl]; exact h)]
        exact (N.M.P.obj c).refl _
      | isFalse h => match not_lt_split h with
        | ⟨j', e⟩ => by
          subst e
          have hj' : j' < Q.n := Nat.lt_of_add_lt_add_right (by rw [Nat.add_comm A.n Q.n] at hj; exact hj)
          rw [shift_val N.M _ _ A.n hl j', shift_val N.M _ _ A.n hl j', witL_val N.M _ Q.n ρ j' hj']
          exact (N.M.P.obj c).refl _

section Sq

variable {A A' B : SObj} {θ f : GFm} (hθ : IsArr T B A θ) (hf : IsArr T A' A f)

/-- moving a forced arrow along unique values -/
theorem move_vals (N : SModel T) {X Y : SObj} {g : GFm} (hg : IsArr T X Y g) {d : N.D.Ob}
    (σ : Nat → (N.M.P.obj d).car) (ys ys' : List (N.M.P.obj d).car) (hl : lenG ys = Y.n) (hl' : lenG ys' = Y.n)
    (e : ∀ i, i < Y.n → (N.M.P.obj d).eqv (extLV N.M σ ys i) (extLV N.M σ ys' i))
    (h : force N.K N.M d (extLV N.M σ ys) g) : force N.K N.M d (extLV N.M σ ys') g :=
  force_agree N.K N.M g (Y.n + X.n) hg.1 (fun j hj => match Nat.decLt j Y.n with
    | isTrue hj' => e j hj'
    | isFalse hj' => match not_lt_split hj' with
      | ⟨j', eq⟩ => by
        subst eq
        rw [shift_val N.M σ ys Y.n hl j', shift_val N.M σ ys' Y.n hl' j']
        exact (N.M.P.obj d).refl _) h

include hθ hf in
theorem pb_square : ArrEq T A (compF A'.n A.n (projF (pbObj T hθ hf) A'.n 0) f)
    (compF B.n A.n (projF (pbObj T hθ hf) B.n A'.n) θ) := by
  intro N c ρ ys hl
  refine (comp_proj T (pbObj T hθ hf) A' A 0 (by show 0 + A'.n ≤ A'.n + B.n; rw [Nat.zero_add]; exact Nat.le_add_right _ _)
    (pb_A' T hf) hf N c ρ ys hl).trans (Iff.trans ⟨fun ⟨hP, h1⟩ => ⟨hP, ?_⟩, fun ⟨hP, h2⟩ => ⟨hP, ?_⟩⟩
    (comp_proj T (pbObj T hθ hf) B A A'.n (Nat.le_refl _) (pb_B T hθ) hθ N c ρ ys hl).symm)
  · have W := exN_wit N.K N.M _ A.n ρ hP
    refine force_local N.K N.M N.closed θ _ _ W (fun d g ⟨ys', hl', fb⟩ => ?_)
    have b := (pb_body T N (θ := θ) (f := f) (resV N.M g ρ) ys' hl').1 fb
    have hyl : lenG (lmapG (N.M.P.map g) ys) = A.n := (len_lmapG _ ys).trans hl
    have f1 : force N.K N.M d (extLV N.M (resV N.M g ρ) (lmapG (N.M.P.map g) ys)) f :=
      force_resp N.K N.M f (res_block N.M g (fun i => ρ (i + 0)) ys) (force_stable N.K N.M f g _ h1)
    have e := hf.2.2.2 N d (resV N.M g ρ) _ ys' hyl hl' f1 b.2
    have e' : ∀ i, i < A.n → (N.M.P.obj d).eqv (extLV N.M (fun j => resV N.M g ρ (j + A'.n)) ys' i)
        (extLV N.M (fun j => resV N.M g ρ (j + A'.n)) (lmapG (N.M.P.map g) ys) i) := fun i hi => by
      have q1 : extLV N.M (fun j => resV N.M g ρ (j + A'.n)) ys' i = extLV N.M (resV N.M g ρ) ys' i :=
        extLV_lt N.M _ _ ys' i (by rw [hl']; exact hi)
      have q2 : extLV N.M (fun j => resV N.M g ρ (j + A'.n)) (lmapG (N.M.P.map g) ys) i =
          extLV N.M (resV N.M g ρ) (lmapG (N.M.P.map g) ys) i := extLV_lt N.M _ _ _ i (by rw [hyl]; exact hi)
      rw [q1, q2]
      exact (N.M.P.obj d).symm (e i hi)
    exact force_resp N.K N.M θ (fun n => (N.M.P.obj d).symm (res_block N.M g (fun i => ρ (i + A'.n)) ys n))
      (move_vals T N hθ _ ys' _ hl' hyl e' b.1)
  · have W := exN_wit N.K N.M _ A.n ρ hP
    refine force_local N.K N.M N.closed f _ _ W (fun d g ⟨ys', hl', fb⟩ => ?_)
    have b := (pb_body T N (θ := θ) (f := f) (resV N.M g ρ) ys' hl').1 fb
    have hyl : lenG (lmapG (N.M.P.map g) ys) = A.n := (len_lmapG _ ys).trans hl
    have θ1 : force N.K N.M d (extLV N.M (fun j => resV N.M g ρ (j + A'.n)) (lmapG (N.M.P.map g) ys)) θ :=
      force_resp N.K N.M θ (res_block N.M g (fun i => ρ (i + A'.n)) ys) (force_stable N.K N.M θ g _ h2)
    have e := hθ.2.2.2 N d _ _ ys' hyl hl' θ1 b.1
    have e' : ∀ i, i < A.n → (N.M.P.obj d).eqv (extLV N.M (resV N.M g ρ) ys' i)
        (extLV N.M (resV N.M g ρ) (lmapG (N.M.P.map g) ys) i) := fun i hi => by
      have q1 : extLV N.M (resV N.M g ρ) ys' i = extLV N.M (fun j => resV N.M g ρ (j + A'.n)) ys' i :=
        extLV_lt N.M _ _ ys' i (by rw [hl']; exact hi)
      have q2 : extLV N.M (resV N.M g ρ) (lmapG (N.M.P.map g) ys) i =
          extLV N.M (fun j => resV N.M g ρ (j + A'.n)) (lmapG (N.M.P.map g) ys) i :=
        extLV_lt N.M _ _ _ i (by rw [hyl]; exact hi)
      rw [q1, q2]
      exact (N.M.P.obj d).symm (e i hi)
    exact force_resp N.K N.M f (fun n => (N.M.P.obj d).symm (res_block N.M g (fun i => ρ (i + 0)) ys n))
      (move_vals T N hf _ ys' _ hl' hyl e' b.2)

end Sq

end Gt

end Found

#print axioms Found.Gt.comp_proj
#print axioms Found.Gt.move_vals
#print axioms Found.Gt.pb_square
