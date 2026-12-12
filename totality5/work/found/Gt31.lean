/-
  T194 (classifying topos), part 31. found/Gt31 — the glued formula is
  single-valued when the arrows m_n agree on overlaps (semantic
  compatibility), hence an arrow A → X of the syntactic category.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt30

namespace Found

namespace Gt

open Sh

theorem witL_congr {C : ECat.{0, 0}} (M : @GStr C) {c : C.Ob} {τ τ' : Nat → (M.P.obj c).car} (h : ∀ j, τ j = τ' j) :
    (n : Nat) → witL M τ n = witL M τ' n
  | 0 => rfl
  | n + 1 => by
    show τ n :: witL M τ n = τ' n :: witL M τ' n
    rw [h n, witL_congr M h n]

variable (T : Seq → Prop) {A X : SObj} (F : CFam T A) (mx : (n : Nat) → (SynCat T).Hom (F.B n) X)

/-- semantic compatibility of the arrows on overlaps -/
def CmpG : Prop :=
  ∀ n k (N : SModel T) c (ρ : Nat → (N.M.P.obj c).car) (xs xs' zs zs' : List (N.M.P.obj c).car),
    lenG xs = (F.B n).n → lenG xs' = (F.B k).n → lenG zs = X.n → lenG zs' = X.n →
    force N.K N.M c (extLV N.M (extLV N.M ρ xs) (witL N.M ρ A.n)) (F.u n).1 →
    force N.K N.M c (extLV N.M (extLV N.M ρ xs') (witL N.M ρ A.n)) (F.u k).1 →
    force N.K N.M c (extLV N.M (extLV N.M ρ xs) zs) (mx n).1 →
    force N.K N.M c (extLV N.M (extLV N.M ρ xs') zs') (mx k).1 →
    ∀ i, i < X.n → (N.M.P.obj c).eqv (extLV N.M ρ zs i) (extLV N.M ρ zs' i)

theorem glT_fn (hc : CmpG T F mx) (N : SModel T) {c : N.D.Ob} (ρ : Nat → (N.M.P.obj c).car)
    (ys ys' : List (N.M.P.obj c).car) (hl : lenG ys = X.n) (hl' : lenG ys' = X.n)
    (h : force N.K N.M c (extLV N.M ρ ys) (glT T F mx)) (h' : force N.K N.M c (extLV N.M ρ ys') (glT T F mx)) :
    ∀ i, i < X.n → (N.M.P.obj c).eqv (extLV N.M ρ ys i) (extLV N.M ρ ys' i) := by
  let V := extLV N.M (extLV N.M ρ ys') ys
  have hV : force N.K N.M c V (eqOff X.n X.n) := by
    refine force_local N.K N.M N.closed _ V _ (cov_meet N.K (cov_decS N.K N.M A X F.B _ _ _ h)
      (cov_decS N.K N.M A X F.B _ _ _ h')) (fun d g ⟨⟨n, xs, hxl, hb⟩, ⟨k, xs', hxl', hb'⟩⟩ => ?_)
    let W1 := resV N.M g (extLV N.M ρ ys)
    let W2 := resV N.M g (extLV N.M ρ ys')
    have e12 : ∀ j, W2 (j + X.n) = W1 (j + X.n) := fun j => by
      show N.M.P.map g (extLV N.M ρ ys' (j + X.n)) = N.M.P.map g (extLV N.M ρ ys (j + X.n))
      rw [shift_val N.M ρ ys' X.n hl' j, shift_val N.M ρ ys X.n hl j]
    have d1 := (disj_at N.K N.M A.n (F.B n).n X.n _ _ (F.u n).2.1 (mx n).2.1 W1 xs hxl).1 hb
    have d2 := (disj_at N.K N.M A.n (F.B k).n X.n _ _ (F.u k).2.1 (mx k).2.1 W2 xs' hxl').1 hb'
    have wl : witL N.M (fun j => W2 (j + X.n)) A.n = witL N.M (fun j => W1 (j + X.n)) A.n := witL_congr N.M e12 A.n
    have F2 : force N.K N.M d (extLV N.M (extLV N.M (fun j => W1 (j + X.n)) xs')
        (witL N.M (fun j => W1 (j + X.n)) A.n)) (F.u k).1 := by
      rw [← wl]
      exact force_eqval N.K N.M (fun m => extLV_base N.M (extLV_base N.M e12 xs') _ m) _ d2.1
    have M2 : force N.K N.M d (extLV N.M (extLV N.M (fun j => W1 (j + X.n)) xs') (witL N.M W2 X.n)) (mx k).1 :=
      force_eqval N.K N.M (fun m => extLV_base N.M (extLV_base N.M e12 xs') _ m) _ d2.2
    have r := hc n k N d _ xs xs' _ _ hxl hxl' (len_witL N.M W1 X.n) (len_witL N.M W2 X.n) d1.1 F2 d1.2 M2
    refine (force_eqOff N.K N.M X.n X.n _).2 (fun i hi => ?_)
    have q := r i hi
    rw [witL_val N.M W1 X.n _ i hi, witL_val N.M W2 X.n _ i hi] at q
    show (N.M.P.obj d).eqv (N.M.P.map g (V i)) (N.M.P.map g (V (i + X.n)))
    have v1 : V i = extLV N.M ρ ys i := extLV_lt N.M (extLV N.M ρ ys') ρ ys i (by rw [hl]; exact hi)
    have v2 : V (i + X.n) = extLV N.M ρ ys' i := shift_val N.M _ ys X.n hl i
    rw [v1, v2]
    exact q
  intro i hi
  have q := (force_eqOff N.K N.M X.n X.n V).1 hV i hi
  have v1 : V i = extLV N.M ρ ys i := extLV_lt N.M (extLV N.M ρ ys') ρ ys i (by rw [hl]; exact hi)
  have v2 : V (i + X.n) = extLV N.M ρ ys' i := shift_val N.M _ ys X.n hl i
  rw [v1, v2] at q
  exact q

theorem glT_arr (hcov : ∀ (N : SModel T) c (ρ : Nat → (N.M.P.obj c).car), force N.K N.M c ρ A.φ →
      N.K.cov (hitF T N F ρ)) (hc : CmpG T F mx) : IsArr T A X (glT T F mx) :=
  ⟨fv_glF A X F.B _ _ (fun n => (F.u n).2.1) (fun n => (mx n).2.1),
   fun N _ ρ ys hl h => ⟨glT_A T F mx N ρ ys hl h, glT_X T F mx N ρ ys h⟩,
   fun N _ ρ hφ => glT_tot T F mx hcov N ρ hφ,
   fun N _ ρ ys ys' hl hl' h h' => glT_fn T F mx hc N ρ ys ys' hl hl' h h'⟩

end Gt

end Found

#print axioms Found.Gt.witL_congr
#print axioms Found.Gt.glT_fn
#print axioms Found.Gt.glT_arr
