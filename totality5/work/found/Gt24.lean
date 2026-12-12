/-
  T194 (classifying topos), part 24. found/Gt24 — the coverage is
  transitive (an element hit by u ∈ S, whose source value is hit by
  v ∈ u*R, is hit by v ; u ∈ R), so (C_T, J_T) is a site: the syntactic
  site of the geometric theory T.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt23

namespace Found

namespace Gt

open Sh

variable (T : Seq → Prop)

theorem covT_trans {A : SObj} {S R : Sieve (SynCat T) A} (hS : CovT T S)
    (h : ∀ B (u : (SynCat T).Hom B A), S.S u → CovT T (pullS u R)) : CovT T R := by
  intro N c ρ hφ
  refine N.K.trans (hS N c ρ hφ) (fun d g ⟨B, u, hu, σ, ys, hl, he, fu⟩ => ?_)
  have hB := (u.2.2.1 N d σ ys hl fu).1
  refine cov_mono N.K (h B u hu N d σ hB) (fun e k ⟨B', v, hv, σ2, ys2, hl2, he2, fv⟩ => ?_)
  have hyk : lenG (lmapG (N.M.P.map k) ys) = A.n := (len_lmapG _ ys).trans hl
  refine ⟨B', (SynCat T).comp v u, hv, σ2, lmapG (N.M.P.map k) ys, hyk, fun i hi => ?_, ?_⟩
  · rw [extLV_lt N.M σ2 (resV N.M k σ) _ i (by rw [hyk]; exact hi)]
    exact (N.M.P.obj e).trans ((N.M.P.obj e).symm (res_block N.M k σ ys i))
      ((N.M.P.obj e).trans (N.M.P.map_eqv k (he i hi)) (res_comp N.M g k ρ i))
  · have u1 := force_resp N.K N.M u.1 (res_block N.M k σ ys) (force_stable N.K N.M u.1 k _ fu)
    have u2 : force N.K N.M e (extLV N.M (extLV N.M σ2 ys2) (lmapG (N.M.P.map k) ys)) u.1 := by
      refine force_agree N.K N.M u.1 (A.n + B.n) u.2.1 (fun j hj => ?_) u1
      exact match Nat.decLt j A.n with
      | isTrue hj' => by
        rw [extLV_lt N.M (resV N.M k σ) (extLV N.M σ2 ys2) _ j (by rw [hyk]; exact hj')]
        exact (N.M.P.obj e).refl _
      | isFalse hj' => match not_lt_split hj' with
        | ⟨j', eq⟩ => by
          subst eq
          have hj'' : j' < B.n := Nat.lt_of_add_lt_add_right (by rw [Nat.add_comm A.n B.n] at hj; exact hj)
          rw [shift_val N.M _ _ A.n hyk j', shift_val N.M _ _ A.n hyk j']
          exact (N.M.P.obj e).symm (he2 j' hj'')
    exact exN_of N.K N.M _ B.n _ ys2 hl2
      ((force_body N.K N.M v.1 u.1 B.n A.n u.2.1 σ2 _ ys2 hl2 hyk).2 ⟨fv, u2⟩)

/-- the syntactic site of T -/
def JT : GTop (SynCat T) where
  cov := CovT T
  resp := covT_resp T
  top := covT_top T
  pull := fun {_ _} f {_} hS => covT_pull T f hS
  trans := fun hS h => covT_trans T hS (fun B u hu => h B u hu)

end Gt

end Found

#print axioms Found.Gt.covT_trans
#print axioms Found.Gt.JT
