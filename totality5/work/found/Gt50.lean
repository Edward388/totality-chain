/-
  T194 (classifying topos), part 50. found/Gt50 — continuous and flat
  (filtering) functors from a site into a sheaf category, elementwise:
  continuous = covering sieves go to jointly locally surjective families;
  flat = locally nonempty, locally a common source for two elements,
  locally an equalizing source for two parallel arrows that agree on an
  element. The functor F_N of an inhabited model is continuous.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt49

namespace Found

namespace Gt

open Sh

section Gen

variable {C D : ECat.{0, 0}} (J : GTop C) (K : GTop D) (F : EFun C (ShCat K))

/-- the stages where x is hit by the image of some arrow of S -/
def HitS {A : C.Ob} (S : Sieve C A) {c : D.Ob} (x : ((F.obj A).1.obj c).car) : Sieve D c where
  S := fun {d} g => ∃ (B : C.Ob) (u : C.Hom B A) (_ : S.S u) (y : ((F.obj B).1.obj d).car),
    ((F.obj A).1.obj d).eqv ((F.map u).app d y) ((F.obj A).1.map g x)
  resp := fun e ⟨B, u, hu, y, hy⟩ => ⟨B, u, hu, y, ((F.obj A).1.obj _).trans hy ((F.obj A).1.map_resp x e)⟩
  stable := fun {_ _} {g} ⟨B, u, hu, y, hy⟩ h => ⟨B, u, hu, (F.obj B).1.map h y,
    ((F.obj A).1.obj _).trans ((F.map u).nat h y) (((F.obj A).1.obj _).trans ((F.obj A).1.map_eqv h hy)
      (((F.obj A).1.obj _).symm ((F.obj A).1.map_comp h g x)))⟩

def ContF : Prop :=
  ∀ (A : C.Ob) (S : Sieve C A), J.cov S → ∀ (c : D.Ob) (x : ((F.obj A).1.obj c).car), K.cov (HitS K F S x)

end Gen

section FNc

variable {T : Seq → Prop} (N : SModel T) (Kc : CP.Classical') (hI : Inh N)

/-- a source valuation gives a tuple satisfying B.φ -/
theorem sat_of_val (B : SObj) {e : N.D.Ob} (σ' : Nat → (N.M.P.obj e).car) (hB : force N.K N.M e σ' B.φ) :
    SatT N B (fun i _ => σ' i) := fun _ f' ρ =>
  force_agree N.K N.M B.φ B.n B.fv (fun i hi => by rw [tv_lt N ρ _ hi]; exact (N.M.P.obj _).refl _)
    (force_stable N.K N.M B.φ f' σ' hB)

theorem fn_cont : ContF (JTc T Kc) N.K (FN N Kc hI) := by
  intro A S hS c x
  match hS with
  | ⟨F, hF, hcov⟩ =>
  refine N.K.trans (hI c) (fun d f ⟨p, _⟩ => ?_)
  let σ := tv N (fun _ => p) (resT N f x.1)
  refine cov_mono N.K (hcov N d σ (x.2 d f (fun _ => p))) (fun e h ⟨n, σ', ys, hyl, he, hu⟩ => ?_)
  have hB := ((F.u n).2.2.1 N e σ' ys hyl hu).1
  let y : ((FP N (F.B n)).obj e).car := ⟨fun i _ => σ' i, sat_of_val N (F.B n) σ' hB⟩
  have r : RelT N (F.u n).1 y.1 (resT N (N.D.comp h f) x.1) := fun d' f' ρ => by
    refine force_agree N.K N.M _ (A.n + (F.B n).n) (F.u n).2.1 (fun m hm => ?_) (force_stable N.K N.M _ f' _ hu)
    match Nat.decLt m A.n with
    | isTrue hm' =>
      rw [tv_lt N _ _ hm']
      have q := he m hm'
      have q2 : σ m = N.M.P.map f (x.1 m hm') := tv_lt N _ _ hm'
      show (N.M.P.obj d').eqv (N.M.P.map f' (extLV N.M σ' ys m)) (N.M.P.map f' (N.M.P.map (N.D.comp h f) (x.1 m hm')))
      refine N.M.P.map_eqv f' ((N.M.P.obj e).trans q ?_)
      show (N.M.P.obj e).eqv (N.M.P.map h (σ m)) _
      rw [q2]
      exact (N.M.P.obj e).symm (N.M.P.map_comp h f (x.1 m hm'))
    | isFalse hm' => match not_lt_split hm' with
      | ⟨j, eq⟩ =>
        subst eq
        have hj : j < (F.B n).n := Nat.lt_of_add_lt_add_right (by rw [Nat.add_comm A.n] at hm; exact hm)
        rw [tv_ge, tv_lt N ρ _ hj]
        show (N.M.P.obj d').eqv (N.M.P.map f' (extLV N.M σ' ys (j + A.n))) _
        rw [shift_val N.M σ' ys A.n hyl j]
        exact (N.M.P.obj d').refl _
  exact ⟨F.B n, F.u n, hF n, y, relT_uniq N hI (F.u n).2 (fmap_rel N Kc hI (F.u n).2 y) r⟩

end FNc

end Gt

end Found

#print axioms Found.Gt.HitS
#print axioms Found.Gt.sat_of_val
#print axioms Found.Gt.fn_cont
