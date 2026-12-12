/-
  T194 (classifying topos), part 26. found/Gt26 — the countable syntactic
  coverage: a sieve covers when some countable family of its arrows hits
  every element locally. Hitting by a pullback projection (factored out of
  Gt23), and the countable families.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt25

namespace Found

namespace Gt

open Sh

variable (T : Seq → Prop)

/-- the first projection of a pullback hits the element ρ at the stage where u hits f(ρ) -/
theorem pull_hit {A A' B : SObj} (f : (SynCat T).Hom A' A) (u : (SynCat T).Hom B A) (N : SModel T)
    {c d e : N.D.Ob} (g : N.D.Hom d c) (h : N.D.Hom e d) (ρ : Nat → (N.M.P.obj c).car)
    (ys : List (N.M.P.obj d).car) (hl : lenG ys = A.n) (ff : force N.K N.M d (extLV N.M (resV N.M g ρ) ys) f.1)
    (σ : Nat → (N.M.P.obj e).car) (ys2 : List (N.M.P.obj e).car) (hl2 : lenG ys2 = A.n)
    (he2 : ∀ i, i < A.n → (N.M.P.obj e).eqv (extLV N.M σ ys2 i) (resV N.M h (extLV N.M (resV N.M g ρ) ys) i))
    (fu : force N.K N.M e (extLV N.M σ ys2) u.1) :
    ∃ (σ' : Nat → (N.M.P.obj e).car) (ys' : List (N.M.P.obj e).car), lenG ys' = A'.n ∧
      (∀ i, i < A'.n → (N.M.P.obj e).eqv (extLV N.M σ' ys' i) (resV N.M (N.D.comp h g) ρ i)) ∧
      force N.K N.M e (extLV N.M σ' ys') (projF (pbObj T u.2 f.2) A'.n 0) := by
  let ρe := resV N.M h (resV N.M g ρ)
  have hwl := len_witL N.M ρe A'.n
  let σ' := extLV N.M σ (witL N.M ρe A'.n)
  have σB : ∀ j, σ' (j + A'.n) = σ j := fun j => shift_val N.M σ _ A'.n hwl j
  have σA : ∀ j, j < A'.n → σ' j = ρe j := fun j hj => witL_val N.M ρe A'.n σ j hj
  refine ⟨σ', witL N.M ρe A'.n, hwl, fun i hi => ?_, ?_, ?_⟩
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


/-- a countable family of arrows into A -/
structure CFam (A : SObj) where
  B : Nat → SObj
  u : (n : Nat) → (SynCat T).Hom (B n) A

/-- the stages where some member of the family hits ρ -/
def hitF (N : SModel T) {A : SObj} (F : CFam T A) {c : N.D.Ob} (ρ : Nat → (N.M.P.obj c).car) : Sieve N.D c where
  S := fun {d} g => ∃ (n : Nat) (σ : Nat → (N.M.P.obj d).car) (ys : List (N.M.P.obj d).car),
    lenG ys = A.n ∧ (∀ i, i < A.n → (N.M.P.obj d).eqv (extLV N.M σ ys i) (resV N.M g ρ i)) ∧
    force N.K N.M d (extLV N.M σ ys) (F.u n).1
  resp := fun e ⟨n, σ, ys, hl, he, hf⟩ => ⟨n, σ, ys, hl,
    fun i hi => (N.M.P.obj _).trans (he i hi) (N.M.P.map_resp (ρ i) e), hf⟩
  stable := fun {_ _} {g} ⟨n, σ, ys, hl, he, hf⟩ k => ⟨n, resV N.M k σ, lmapG (N.M.P.map k) ys,
    (len_lmapG _ ys).trans hl,
    fun i hi => (N.M.P.obj _).trans ((N.M.P.obj _).symm (res_block N.M k σ ys i))
      ((N.M.P.obj _).trans (N.M.P.map_eqv k (he i hi)) (res_comp N.M g k ρ i)),
    force_resp N.K N.M (F.u n).1 (res_block N.M k σ ys) (force_stable N.K N.M (F.u n).1 k _ hf)⟩

/-- countable coverage -/
def CovC {A : SObj} (S : Sieve (SynCat T) A) : Prop :=
  ∃ F : CFam T A, (∀ n, S.S (F.u n)) ∧
    ∀ (N : SModel T) c (ρ : Nat → (N.M.P.obj c).car), force N.K N.M c ρ A.φ → N.K.cov (hitF T N F ρ)

theorem covC_resp {A : SObj} {S S' : Sieve (SynCat T) A} (h : SEq S S') (hS : CovC T S) : CovC T S' :=
  match hS with
  | ⟨F, hF, hc⟩ => ⟨F, fun n => (h _ (F.u n)).1 (hF n), hc⟩

theorem covC_top (A : SObj) : CovC T (maxS A) :=
  ⟨⟨fun _ => A, fun _ => (SynCat T).id A⟩, fun _ => trivial, fun N c ρ hφ =>
    cov_mono N.K (N.K.top c) (fun d g _ => ⟨0, resV N.M g ρ, witL N.M (resV N.M g ρ) A.n,
      len_witL N.M _ A.n, fun i hi => by rw [witL_val N.M _ A.n _ i hi]; exact (N.M.P.obj d).refl _,
      id_hits T N A (resV N.M g ρ) (force_stable N.K N.M A.φ g ρ hφ)⟩)⟩

theorem covC_pull {A A' : SObj} (f : (SynCat T).Hom A' A) {S : Sieve (SynCat T) A} (hS : CovC T S) :
    CovC T (pullS f S) :=
  match hS with
  | ⟨F, hF, hc⟩ =>
    ⟨⟨fun n => pbObj T (F.u n).2 f.2, fun n => ⟨projF (pbObj T (F.u n).2 f.2) A'.n 0, pi1_arr T (F.u n).2 f.2⟩⟩,
     fun n =>
      have sq : (SynCat T).heq ((SynCat T).comp ⟨projF (pbObj T (F.u n).2 f.2) A'.n 0, pi1_arr T (F.u n).2 f.2⟩ f)
          ((SynCat T).comp ⟨projF (pbObj T (F.u n).2 f.2) (F.B n).n A'.n, pi2_arr T (F.u n).2 f.2⟩ (F.u n)) :=
        pb_square T (F.u n).2 f.2
      S.resp ((SynCat T).hsymm sq) (S.stable (hF n) _),
     fun N c ρ hφ => by
      have W1 := exN_wit N.K N.M f.1 A.n ρ (f.2.2.2.1 N c ρ hφ)
      refine N.K.trans W1 (fun d g ⟨ys, hl, ff⟩ => ?_)
      have hA := (f.2.2.1 N d (resV N.M g ρ) ys hl ff).2
      refine cov_mono N.K (hc N d _ hA) (fun e h ⟨n, σ, ys2, hl2, he2, fu⟩ => ?_)
      match pull_hit T f (F.u n) N g h ρ ys hl ff σ ys2 hl2 he2 fu with
      | ⟨σ', ys', hl', he', hf'⟩ => exact ⟨n, σ', ys', hl', he', hf'⟩⟩

/-- the hit of a composite v ; u (u hits ρ at σ, v hits σ) -/
theorem comp_hit {A B B' : SObj} (u : (SynCat T).Hom B A) (v : (SynCat T).Hom B' B) (N : SModel T)
    {d e : N.D.Ob} (k : N.D.Hom e d) (σ : Nat → (N.M.P.obj d).car) (ys : List (N.M.P.obj d).car) (hl : lenG ys = A.n)
    (fu : force N.K N.M d (extLV N.M σ ys) u.1) (σ2 : Nat → (N.M.P.obj e).car) (ys2 : List (N.M.P.obj e).car)
    (hl2 : lenG ys2 = B.n) (he2 : ∀ i, i < B.n → (N.M.P.obj e).eqv (extLV N.M σ2 ys2 i) (resV N.M k σ i))
    (fv : force N.K N.M e (extLV N.M σ2 ys2) v.1) :
    force N.K N.M e (extLV N.M σ2 (lmapG (N.M.P.map k) ys)) ((SynCat T).comp v u).1 := by
  have hyk : lenG (lmapG (N.M.P.map k) ys) = A.n := (len_lmapG _ ys).trans hl
  have u1 := force_resp N.K N.M u.1 (res_block N.M k σ ys) (force_stable N.K N.M u.1 k _ fu)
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
  exact exN_of N.K N.M _ B.n _ ys2 hl2 ((force_body N.K N.M v.1 u.1 B.n A.n u.2.1 σ2 _ ys2 hl2 hyk).2 ⟨fv, u2⟩)

theorem covC_trans (K : CP.Classical') {A : SObj} {S R : Sieve (SynCat T) A} (hS : CovC T S)
    (h : ∀ B (u : (SynCat T).Hom B A), S.S u → CovC T (pullS u R)) : CovC T R := by
  match hS with
  | ⟨F, hF, hc⟩ =>
  let G : (n : Nat) → CFam T (F.B n) := fun n => K.ch (fun G' => (∀ m, (pullS (F.u n) R).S (G'.u m)) ∧
    ∀ (N : SModel T) c (ρ : Nat → (N.M.P.obj c).car), force N.K N.M c ρ (F.B n).φ → N.K.cov (hitF T N G' ρ))
    (h _ (F.u n) (hF n))
  have hG : ∀ n, (∀ m, (pullS (F.u n) R).S ((G n).u m)) ∧
      ∀ (N : SModel T) c (ρ : Nat → (N.M.P.obj c).car), force N.K N.M c ρ (F.B n).φ → N.K.cov (hitF T N (G n) ρ) :=
    fun n => K.ch_spec _ (h _ (F.u n) (hF n))
  let uP : (p : Nat × Nat) → (SynCat T).Hom ((G p.1).B p.2) A := fun p => (SynCat T).comp ((G p.1).u p.2) (F.u p.1)
  refine ⟨⟨fun k => (G (dg k).1).B (dg k).2, fun k => uP (dg k)⟩, fun k => (hG (dg k).1).1 (dg k).2, ?_⟩
  intro N c ρ hφ
  refine N.K.trans (hc N c ρ hφ) (fun d g ⟨n, σ, ys, hl, he, fu⟩ => ?_)
  have hB := ((F.u n).2.2.1 N d σ ys hl fu).1
  refine cov_mono N.K ((hG n).2 N d σ hB) (fun e k ⟨m, σ2, ys2, hl2, he2, fv⟩ => ?_)
  match dg_onto n m with
  | ⟨k', hk⟩ =>
  have hyk : lenG (lmapG (N.M.P.map k) ys) = A.n := (len_lmapG _ ys).trans hl
  refine ⟨k', σ2, lmapG (N.M.P.map k) ys, hyk, fun i hi => ?_, ?_⟩
  · rw [extLV_lt N.M σ2 (resV N.M k σ) _ i (by rw [hyk]; exact hi)]
    exact (N.M.P.obj e).trans ((N.M.P.obj e).symm (res_block N.M k σ ys i))
      ((N.M.P.obj e).trans (N.M.P.map_eqv k (he i hi)) (res_comp N.M g k ρ i))
  · have hc' := comp_hit T (F.u n) ((G n).u m) N k σ ys hl fu σ2 ys2 hl2 he2 fv
    show force N.K N.M e (extLV N.M σ2 (lmapG (N.M.P.map k) ys)) (uP (dg k')).1
    rw [hk]
    exact hc'

/-- the countable syntactic site -/
def JTc (K : CP.Classical') : GTop (SynCat T) where
  cov := CovC T
  resp := covC_resp T
  top := covC_top T
  pull := fun {_ _} f {_} hS => covC_pull T f hS
  trans := fun hS h => covC_trans T K hS (fun B u hu => h B u hu)

end Gt

end Found

#print axioms Found.Gt.pull_hit
#print axioms Found.Gt.covC_resp
#print axioms Found.Gt.covC_top
#print axioms Found.Gt.covC_pull
#print axioms Found.Gt.comp_hit
#print axioms Found.Gt.covC_trans
#print axioms Found.Gt.JTc
