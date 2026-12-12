/-
  T194 (classifying topos), part 17. found/Gt17 — equality of syntactic
  arrows (forcing the same formulas at all (ρ, ȳ) in all sheaf models) and
  the unit laws: id ; θ = θ and θ ; id = θ.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt16

namespace Found

namespace Gt

open Sh

variable (T : Seq → Prop)

def ArrEq (B : SObj) (θ θ' : GFm) : Prop :=
  ∀ (N : SModel T) c (ρ : Nat → (N.M.P.obj c).car) ys, lenG ys = B.n →
    (force N.K N.M c (extLV N.M ρ ys) θ ↔ force N.K N.M c (extLV N.M ρ ys) θ')

variable {X Y : SObj} {θ : GFm}

theorem id_comp_arr (hθ : IsArr T X Y θ) : ArrEq T Y (compF X.n Y.n (idF X) θ) θ := by
  intro N c ρ ys hl
  constructor
  · intro hf
    have W := exN_wit N.K N.M (bodyF X.n Y.n (idF X) θ) X.n _ hf
    refine force_local N.K N.M N.closed θ _ _ W (fun d g ⟨xs, hxl, fb⟩ => ?_)
    have b := body_at T (Y := X) (Z := Y) (θ := idF X) (η := θ) N hθ.1 g ρ ys hl xs hxl fb
    have eb := (force_eqBlock N.K N.M X.n _).1 b.1.2
    have hyl : lenG (lmapG (N.M.P.map g) ys) = Y.n := (len_lmapG _ ys).trans hl
    have θ1 : force N.K N.M d (extLV N.M (resV N.M g ρ) (lmapG (N.M.P.map g) ys)) θ := by
      refine force_agree N.K N.M θ (Y.n + X.n) hθ.1 (fun j hj => ?_) b.2
      exact match Nat.decLt j Y.n with
      | isTrue h => by
        rw [extLV_lt N.M _ (resV N.M g ρ) _ j (by rw [hyl]; exact h)]
        exact (N.M.P.obj d).refl _
      | isFalse h => match not_lt_split h with
        | ⟨j', e⟩ => by
          subst e
          have hj' : j' < X.n := Nat.lt_of_add_lt_add_right (by rw [Nat.add_comm Y.n X.n] at hj; exact hj)
          rw [shift_val N.M _ _ Y.n hyl j', shift_val N.M _ _ Y.n hyl j']
          have q := eb j' hj'
          rw [shift_val N.M _ xs X.n hxl j'] at q
          exact q
    exact force_resp N.K N.M θ (fun n => (N.M.P.obj d).symm (res_block N.M g ρ ys n)) θ1
  · intro hf
    have hφ := (hθ.2.1 N c ρ ys hl hf).1
    have hwl := len_witL N.M ρ X.n
    refine exN_of N.K N.M _ X.n _ (witL N.M ρ X.n) hwl
      ((force_body N.K N.M (idF X) θ X.n Y.n hθ.1 ρ ys _ hwl hl).2 ⟨?_, ?_⟩)
    · refine ⟨(force_ren N.K N.M X.φ _ _).2 (force_eqval N.K N.M
        (fun i => (shift_val N.M ρ _ X.n hwl i).symm) X.φ hφ), (force_eqBlock N.K N.M X.n _).2 (fun i hi => ?_)⟩
      rw [witL_val N.M ρ X.n ρ i hi, shift_val N.M ρ _ X.n hwl i]
      exact (N.M.P.obj c).refl _
    · refine force_agree N.K N.M θ (Y.n + X.n) hθ.1 (fun j hj => ?_) hf
      exact match Nat.decLt j Y.n with
      | isTrue h => by
        rw [extLV_lt N.M ρ (extLV N.M ρ (witL N.M ρ X.n)) ys j (by rw [hl]; exact h)]
        exact (N.M.P.obj c).refl _
      | isFalse h => match not_lt_split h with
        | ⟨j', e⟩ => by
          subst e
          have hj' : j' < X.n := Nat.lt_of_add_lt_add_right (by rw [Nat.add_comm Y.n X.n] at hj; exact hj)
          rw [shift_val N.M _ _ Y.n hl j', shift_val N.M _ _ Y.n hl j', witL_val N.M ρ X.n ρ j' hj']
          exact (N.M.P.obj c).refl _

theorem comp_id_arr (hθ : IsArr T X Y θ) : ArrEq T Y (compF Y.n Y.n θ (idF Y)) θ := by
  intro N c ρ zs hl
  have hid := (id_arr T Y).1
  constructor
  · intro hf
    have W := exN_wit N.K N.M (bodyF Y.n Y.n θ (idF Y)) Y.n _ hf
    refine force_local N.K N.M N.closed θ _ _ W (fun d g ⟨ys, hyl, fb⟩ => ?_)
    have b := body_at T (Y := Y) (Z := Y) (θ := θ) (η := idF Y) N hid g ρ zs hl ys hyl fb
    have eb := (force_eqBlock N.K N.M Y.n _).1 b.2.2
    have hzl : lenG (lmapG (N.M.P.map g) zs) = Y.n := (len_lmapG _ zs).trans hl
    have θ1 : force N.K N.M d (extLV N.M (resV N.M g ρ) (lmapG (N.M.P.map g) zs)) θ := by
      refine force_agree N.K N.M θ (Y.n + X.n) hθ.1 (fun j hj => ?_) b.1
      exact match Nat.decLt j Y.n with
      | isTrue h => by
        have q := eb j h
        rw [extLV_lt N.M _ (resV N.M g ρ) _ j (by rw [hzl]; exact h), shift_val N.M _ _ Y.n hzl j] at q
        exact (N.M.P.obj d).symm q
      | isFalse h => match not_lt_split h with
        | ⟨j', e⟩ => by
          subst e
          rw [shift_val N.M _ _ Y.n hyl j', shift_val N.M _ _ Y.n hzl j']
          exact (N.M.P.obj d).refl _
    exact force_resp N.K N.M θ (fun n => (N.M.P.obj d).symm (res_block N.M g ρ zs n)) θ1
  · intro hf
    have hψ := (hθ.2.1 N c ρ zs hl hf).2
    refine exN_of N.K N.M _ Y.n _ zs hl
      ((force_body N.K N.M θ (idF Y) Y.n Y.n hid ρ zs zs hl hl).2 ⟨hf, ?_, ?_⟩)
    · exact (force_ren N.K N.M Y.φ _ _).2 (force_eqval N.K N.M
        (fun i => (shift_val N.M _ zs Y.n hl i).symm) Y.φ hψ)
    · refine (force_eqBlock N.K N.M Y.n _).2 (fun i hi => ?_)
      rw [extLV_lt N.M (extLV N.M ρ zs) ρ zs i (by rw [hl]; exact hi), shift_val N.M _ zs Y.n hl i]
      exact (N.M.P.obj c).refl _

end Gt

end Found

#print axioms Found.Gt.id_comp_arr
#print axioms Found.Gt.comp_id_arr
