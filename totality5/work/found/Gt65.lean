/-
  T194 (classifying topos), part 65. found/Gt65 — for a flat F, the maps
  F(π_i) : F(A) → F(U1) are jointly monic: two elements with the same
  components are equal (locally they come from one element on which the
  two arrows have equal components, hence are equal arrows).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt64

namespace Found

namespace Gt

open Sh

variable (T : Seq → Prop) {D : ECat.{0, 0}} (K : GTop D) (F : EFun (SynCat T) (ShCat K))

/-- stages where z factors through an arrow equalizing the first n components of u and v -/
def EqU {E A : SObj} (u v : (SynCat T).Hom E A) (n : Nat) {c : D.Ob} (z : ((F.obj E).1.obj c).car) : Sieve D c where
  S := fun {d} g => ∃ (E' : SObj) (w : (SynCat T).Hom E' E) (z' : ((F.obj E').1.obj d).car),
    ((F.obj E).1.obj d).eqv ((F.map w).app d z') ((F.obj E).1.map g z) ∧
    ∀ i (_ : i < n) (h : i < A.n), (SynCat T).heq ((SynCat T).comp w ((SynCat T).comp u (projA T A i h)))
      ((SynCat T).comp w ((SynCat T).comp v (projA T A i h)))
  resp := fun h ⟨E', w, z', h1, hs⟩ => ⟨E', w, z', ((F.obj E).1.obj _).trans h1 ((F.obj E).1.map_resp z h), hs⟩
  stable := fun {_ _} {g} ⟨E', w, z', h1, hs⟩ h => ⟨E', w, (F.obj E').1.map h z',
    ((F.obj E).1.obj _).trans ((F.map w).nat h z') (((F.obj E).1.obj _).trans ((F.obj E).1.map_eqv h h1)
      (((F.obj E).1.obj _).symm ((F.obj E).1.map_comp h g z))), hs⟩

theorem eqz_upto (hF : FlatF K F) {E A : SObj} (u v : (SynCat T).Hom E A) {c : D.Ob} (z : ((F.obj E).1.obj c).car)
    (hz : ∀ i (h : i < A.n), ((F.obj U1).1.obj c).eqv ((F.map ((SynCat T).comp u (projA T A i h))).app c z)
      ((F.map ((SynCat T).comp v (projA T A i h))).app c z)) :
    (n : Nat) → K.cov (EqU T K F u v n z)
  | 0 => cov_mono K (K.top c) (fun d g _ => ⟨E, (SynCat T).id E, (F.obj E).1.map g z, F.map_id E d _,
      fun _ hi _ => absurd hi (Nat.not_lt_zero _)⟩)
  | n + 1 => by
    let C := SynCat T
    let PU := (F.obj U1).1
    refine K.trans (eqz_upto hF u v z hz n) (fun d g ⟨E1, w1, z1, h1, hq1⟩ => ?_)
    match Nat.decLt n A.n with
    | isFalse hn =>
      exact cov_mono K (K.top d) (fun d' g' _ => ⟨E1, w1, (F.obj E1).1.map g' z1,
        ((F.obj E).1.obj d').trans ((F.map w1).nat g' z1) (((F.obj E).1.obj d').trans ((F.obj E).1.map_eqv g' h1)
          (((F.obj E).1.obj d').symm ((F.obj E).1.map_comp g' g z))),
        fun i hi h => match Nat.decLt i n with
          | isTrue hi' => hq1 i hi' h
          | isFalse hi' => by
            have e : i = n := Nat.le_antisymm (Nat.le_of_lt_succ hi) (Nat.le_of_not_lt hi')
            subst e
            exact absurd h hn⟩)
    | isTrue hn =>
    have hab : (PU.obj d).eqv ((F.map (C.comp w1 (C.comp u (projA T A n hn)))).app d z1)
        ((F.map (C.comp w1 (C.comp v (projA T A n hn)))).app d z1) :=
      (PU.obj d).trans (fcomp T K F w1 _ z1) ((PU.obj d).trans ((F.map _).app_eqv d h1)
        ((PU.obj d).trans ((F.map _).nat g z) ((PU.obj d).trans (PU.map_eqv g (hz n hn))
          ((PU.obj d).trans ((PU.obj d).symm ((F.map _).nat g z)) ((PU.obj d).trans
            ((F.map _).app_eqv d (((F.obj E).1.obj d).symm h1)) ((PU.obj d).symm (fcomp T K F w1 _ z1)))))))
    refine cov_mono K (hF.eqz _ _ z1 hab) (fun d' g' ⟨E2, w2, z2, hw2, h2⟩ => ⟨E2, C.comp w2 w1, z2, ?_, fun i hi h => ?_⟩)
    · exact fac_comp T K F w1 w2 g g' h1 h2
    · match Nat.decLt i n with
      | isTrue hi' => exact C.htrans (C.assoc w2 w1 _) (C.htrans (C.comp_resp (C.hrefl w2) (hq1 i hi' h))
          (C.hsymm (C.assoc w2 w1 _)))
      | isFalse hi' =>
        have e : i = n := Nat.le_antisymm (Nat.le_of_lt_succ hi) (Nat.le_of_not_lt hi')
        subst e
        exact C.htrans (C.assoc w2 w1 _) (C.htrans hw2 (C.hsymm (C.assoc w2 w1 _)))

theorem proj_monic (hF : FlatF K F) {A : SObj} {c : D.Ob} (x y : ((F.obj A).1.obj c).car)
    (h : ∀ i (hi : i < A.n), ((F.obj U1).1.obj c).eqv ((F.map (projA T A i hi)).app c x) ((F.map (projA T A i hi)).app c y)) :
    ((F.obj A).1.obj c).eqv x y := by
  let C := SynCat T
  let PU := (F.obj U1).1
  let PA := (F.obj A).1
  refine sheaf_sep K PA (F.obj A).2 c _ (hF.pair x y) x y (fun d g ⟨E, u, v, z, hu, hv⟩ => ?_)
  have hz : ∀ i (hi : i < A.n), (PU.obj d).eqv ((F.map (C.comp u (projA T A i hi))).app d z)
      ((F.map (C.comp v (projA T A i hi))).app d z) := fun i hi =>
    (PU.obj d).trans (fcomp T K F u _ z) ((PU.obj d).trans ((F.map _).app_eqv d hu) ((PU.obj d).trans
      ((F.map _).nat g x) ((PU.obj d).trans (PU.map_eqv g (h i hi)) ((PU.obj d).trans ((PU.obj d).symm ((F.map _).nat g y))
        ((PU.obj d).trans ((F.map _).app_eqv d ((PA.obj d).symm hv)) ((PU.obj d).symm (fcomp T K F v _ z)))))))
  refine sheaf_sep K PA (F.obj A).2 d _ (eqz_upto T K F hF u v z hz A.n) _ _ (fun d' g' ⟨E', w, z', hw, hq⟩ => ?_)
  have ha : C.heq (C.comp w u) (C.comp w v) := arr_ext T _ _ (fun i hi =>
    C.htrans (C.assoc w u _) (C.htrans (hq i hi hi) (C.hsymm (C.assoc w v _))))
  have q : (PA.obj d').eqv ((F.map (C.comp w u)).app d' z') ((F.map (C.comp w v)).app d' z') := F.map_resp ha d' z'
  have qu : (PA.obj d').eqv ((F.map (C.comp w u)).app d' z') (PA.map g' (PA.map g x)) :=
    (PA.obj d').trans (fcomp T K F w u z') ((PA.obj d').trans ((F.map u).app_eqv d' hw)
      ((PA.obj d').trans ((F.map u).nat g' z) (PA.map_eqv g' hu)))
  have qv : (PA.obj d').eqv ((F.map (C.comp w v)).app d' z') (PA.map g' (PA.map g y)) :=
    (PA.obj d').trans (fcomp T K F w v z') ((PA.obj d').trans ((F.map v).app_eqv d' hw)
      ((PA.obj d').trans ((F.map v).nat g' z) (PA.map_eqv g' hv)))
  exact (PA.obj d').trans ((PA.obj d').symm qu) ((PA.obj d').trans q qv)

end Gt

end Found

#print axioms Found.Gt.eqz_upto
#print axioms Found.Gt.proj_monic
