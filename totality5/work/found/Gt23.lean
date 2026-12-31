/-
  T194 (classifying topos), part 23. found/Gt23 — the coverage is stable
  under pullback: if S covers A and f : A' → A, then f*S covers A'; the
  witnesses are the first projections out of pullback objects.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt22

namespace Found

namespace Gt

open Sh

variable (T : Seq → Prop)

theorem extLV_base {D : ECat.{0, 0}} (M : @GStr D) {c : D.Ob} {β β' : Nat → (M.P.obj c).car} (h : ∀ n, β n = β' n) :
    (ds : List (M.P.obj c).car) → ∀ n, extLV M β ds n = extLV M β' ds n
  | [], n => h n
  | a :: ds, n => extLV_base M (β := extV M β a) (β' := extV M β' a) (fun k => match k with
    | 0 => rfl
    | k + 1 => h k) ds n

theorem covT_pull {A A' : SObj} (f : (SynCat T).Hom A' A) {S : Sieve (SynCat T) A} (hS : CovT T S) :
    CovT T (pullS f S) := by
  intro N c ρ hφ
  have W1 := exN_wit N.K N.M f.1 A.n ρ (f.2.2.2.1 N c ρ hφ)
  refine N.K.trans W1 (fun d g ⟨ys, hl, ff⟩ => ?_)
  have hA := (f.2.2.1 N d (resV N.M g ρ) ys hl ff).2
  refine cov_mono N.K (hS N d _ hA) (fun e h ⟨B, u, hu, σ, ys2, hl2, he2, fu⟩ => ?_)
  let P := pbObj T u.2 f.2
  let π' : (SynCat T).Hom P A' := ⟨projF P A'.n 0, pi1_arr T u.2 f.2⟩
  let π : (SynCat T).Hom P B := ⟨projF P B.n A'.n, pi2_arr T u.2 f.2⟩
  have sq : (SynCat T).heq ((SynCat T).comp π' f) ((SynCat T).comp π u) := pb_square T u.2 f.2
  have hπ' : (pullS f S).S π' := S.resp ((SynCat T).hsymm sq) (S.stable hu π)
  let ρe := resV N.M h (resV N.M g ρ)
  have hwl := len_witL N.M ρe A'.n
  let σ' := extLV N.M σ (witL N.M ρe A'.n)
  have σB : ∀ j, σ' (j + A'.n) = σ j := fun j => shift_val N.M σ _ A'.n hwl j
  have σA : ∀ j, j < A'.n → σ' j = ρe j := fun j hj => witL_val N.M ρe A'.n σ j hj
  refine ⟨P, π', hπ', σ', witL N.M ρe A'.n, hwl, fun i hi => ?_, ?_, ?_⟩
  · rw [witL_val N.M ρe A'.n σ' i hi]
    exact res_comp N.M g h ρ i
  · -- the pullback formula at σ'
    refine (force_ren N.K N.M _ _ _).2 (force_eqval N.K N.M (fun i => (shift_val N.M σ' _ A'.n hwl i).symm) _ ?_)
    refine exN_of N.K N.M _ A.n σ' ys2 hl2 ((pb_body T N (θ := u.1) (f := f.1) σ' ys2 hl2).2 ⟨?_, ?_⟩)
    · exact force_eqval N.K N.M (fun n => (extLV_base N.M (fun j => (σB j).symm) ys2 n)) _ fu
    · have hyh : lenG (lmapG (N.M.P.map h) ys) = A.n := (len_lmapG _ ys).trans hl
      have f1 := force_resp N.K N.M f.1 (res_block N.M h (resV N.M g ρ) ys) (force_stable N.K N.M f.1 h _ ff)
      refine force_agree N.K N.M f.1 (A.n + A'.n) f.2.1 (fun j hj => ?_) f1
      exact match Nat.decLt j A.n with
      | isTrue hj' => by
          rw [extLV_lt N.M σ' σ ys2 j (by rw [hl2]; exact hj')]
          exact (N.M.P.obj e).symm ((N.M.P.obj e).trans (he2 j hj') (res_block N.M h (resV N.M g ρ) ys j))
      | isFalse hj' => match not_lt_split hj' with
        | ⟨j', eq⟩ => by
          subst eq
          have hj'' : j' < A'.n := Nat.lt_of_add_lt_add_right (by rw [Nat.add_comm A.n A'.n] at hj; exact hj)
          rw [shift_val N.M _ _ A.n hyh j', shift_val N.M _ _ A.n hl2 j', σA j' hj'']
          exact (N.M.P.obj e).refl _
  · refine (force_eqOff N.K N.M A'.n (A'.n + 0) _).2 (fun i hi => ?_)
    rw [witL_val N.M ρe A'.n σ' i hi]
    show (N.M.P.obj e).eqv (ρe i) (extLV N.M σ' (witL N.M ρe A'.n) (i + A'.n))
    rw [shift_val N.M σ' _ A'.n hwl i, σA i hi]
    exact (N.M.P.obj e).refl _

end Gt

end Found

#print axioms Found.Gt.covT_pull
#print axioms Found.Gt.extLV_base
