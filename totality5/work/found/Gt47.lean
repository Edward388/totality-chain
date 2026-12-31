/-
  T194 (classifying topos), part 47. found/Gt47 — arrows of the syntactic
  category in a sheaf model: θ relates tuples x (of A) and y (of B) when
  θ(y, x) holds at every later stage. The relation respects equivalence
  and restriction; in an inhabited model (every stage covered by stages
  with an element) it is single-valued and locally total.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt46

namespace Found

namespace Gt

open Sh

variable {T : Seq → Prop} (N : SModel T)

/-- θ(y, x) at every later stage -/
def RelT (θ : GFm) {a b : Nat} {c : N.D.Ob} (x : Tup N a c) (y : Tup N b c) : Prop :=
  ∀ d (f : N.D.Hom d c) (ρ : Nat → (N.M.P.obj d).car), force N.K N.M d (tv N (tv N ρ (resT N f x)) (resT N f y)) θ

theorem relT_resp (θ : GFm) {a b : Nat} {c : N.D.Ob} {x x' : Tup N a c} {y y' : Tup N b c}
    (hx : ∀ i (h : i < a), (N.M.P.obj c).eqv (x i h) (x' i h)) (hy : ∀ i (h : i < b), (N.M.P.obj c).eqv (y i h) (y' i h))
    (r : RelT N θ x y) : RelT N θ x' y' := fun d f ρ =>
  force_resp N.K N.M θ (tv_eqv N (fun i h => N.M.P.map_eqv f (hy i h))
    (tv_eqv N (fun i h => N.M.P.map_eqv f (hx i h)) (fun _ => (N.M.P.obj d).refl _))) (r d f ρ)

theorem relT_res (θ : GFm) {a b : Nat} {c e : N.D.Ob} (g : N.D.Hom e c) {x : Tup N a c} {y : Tup N b c}
    (r : RelT N θ x y) : RelT N θ (resT N g x) (resT N g y) := fun d f ρ =>
  force_resp N.K N.M θ (tv_eqv N (fun i h => N.M.P.map_comp f g (y i h))
    (tv_eqv N (fun i h => N.M.P.map_comp f g (x i h)) (fun _ => (N.M.P.obj d).refl _))) (r d (N.D.comp f g) ρ)

/-- stages with an element -/
def InhS (c : N.D.Ob) : Sieve N.D c where
  S := fun {d} _ => ∃ _ : (N.M.P.obj d).car, True
  resp := fun _ h => h
  stable := fun {_ _} {_} ⟨p, _⟩ g => ⟨N.M.P.map g p, trivial⟩

/-- the model is inhabited: every stage is covered by stages with an element -/
def Inh : Prop := ∀ c, N.K.cov (InhS N c)

theorem tv_list {n : Nat} {c : N.D.Ob} (β : Nat → (N.M.P.obj c).car) (t : Tup N n c) :
    ∀ i, extLV N.M β (witL N.M (tv N β t) n) i = tv N β t i := fun i =>
  match Nat.decLt i n with
  | isTrue h => witL_val N.M _ n β i h
  | isFalse h => match not_lt_split h with
    | ⟨j, e⟩ => by
      subst e
      rw [shift_val N.M β _ n (len_witL N.M _ n) j, tv_ge]

theorem relT_uniq (hI : Inh N) {A B : SObj} {θ : GFm} (hθ : IsArr T A B θ) {c : N.D.Ob} {x : Tup N A.n c}
    {y y' : Tup N B.n c} (r : RelT N θ x y) (r' : RelT N θ x y') :
    ∀ i (h : i < B.n), (N.M.P.obj c).eqv (y i h) (y' i h) := fun i h =>
  N.closed.sep c _ (hI c) (y i h) (y' i h) (fun d f ⟨p, _⟩ => by
    let β := tv N (fun _ => p) (resT N f x)
    have f1 := force_eqval N.K N.M (fun j => (tv_list N β (resT N f y) j).symm) θ (r d f (fun _ => p))
    have f2 := force_eqval N.K N.M (fun j => (tv_list N β (resT N f y') j).symm) θ (r' d f (fun _ => p))
    have q := hθ.2.2.2 N d β _ _ (len_witL N.M _ B.n) (len_witL N.M _ B.n) f1 f2 i h
    rw [tv_list, tv_list, tv_lt N β _ h, tv_lt N β _ h] at q
    exact q)

/-- stages where x has an image under θ -/
def WitT {A B : SObj} (θ : GFm) {c : N.D.Ob} (x : Tup N A.n c) : Sieve N.D c where
  S := fun {e} g => ∃ y : Tup N B.n e, SatT N B y ∧ RelT N θ (resT N g x) y
  resp := fun {_} {_ _} e ⟨y, hy, r⟩ => ⟨y, hy, relT_resp N θ (fun i h => N.M.P.map_resp (x i h) e)
    (fun _ _ => (N.M.P.obj _).refl _) r⟩
  stable := fun {_ _} {g} ⟨y, hy, r⟩ h => ⟨resT N h y, ((FP N B).map h ⟨y, hy⟩).2,
    relT_resp N θ (fun i hi => (N.M.P.obj _).symm (N.M.P.map_comp h g (x i hi))) (fun _ _ => (N.M.P.obj _).refl _)
      (relT_res N θ h r)⟩

theorem witT_cov (hI : Inh N) {A B : SObj} {θ : GFm} (hθ : IsArr T A B θ) {c : N.D.Ob} (x : Tup N A.n c)
    (hx : SatT N A x) : N.K.cov (WitT N (B := B) θ x) := by
  refine N.K.trans (hI c) (fun d f ⟨p, _⟩ => ?_)
  let β := tv N (fun _ => p) (resT N f x)
  have hT := hθ.2.2.1 N d β (hx d f (fun _ => p))
  refine cov_mono N.K (exN_wit N.K N.M θ B.n β hT) (fun e g ⟨ys, hyl, fθ⟩ => ?_)
  let β' := resV N.M g β
  let y : Tup N B.n e := fun i _ => extLV N.M β' ys i
  refine ⟨y, fun d' f' ρ => ?_, fun d' f' ρ => ?_⟩
  · have hB := (hθ.2.1 N e β' ys hyl fθ).2
    refine force_agree N.K N.M B.φ B.n B.fv (fun m hm => ?_) (force_stable N.K N.M B.φ f' _ hB)
    rw [tv_lt N ρ _ hm]; exact (N.M.P.obj d').refl _
  · refine force_agree N.K N.M θ (B.n + A.n) hθ.1 (fun m hm => ?_) (force_stable N.K N.M θ f' _ fθ)
    match Nat.decLt m B.n with
    | isTrue h => rw [tv_lt N _ _ h]; exact (N.M.P.obj d').refl _
    | isFalse h => match not_lt_split h with
      | ⟨j, eq⟩ =>
        subst eq
        have hj : j < A.n := Nat.lt_of_add_lt_add_right (by rw [Nat.add_comm B.n A.n] at hm; exact hm)
        rw [tv_ge, tv_lt N ρ _ hj]
        show (N.M.P.obj d').eqv (N.M.P.map f' (extLV N.M β' ys (j + B.n))) _
        rw [shift_val N.M β' ys B.n hyl j]
        show (N.M.P.obj d').eqv (N.M.P.map f' (N.M.P.map g (tv N (fun _ => p) (resT N f x) j))) _
        rw [tv_lt N _ _ hj]
        exact N.M.P.map_eqv f' ((N.M.P.obj e).symm (N.M.P.map_comp g f (x j hj)))

end Gt

end Found

#print axioms Found.Gt.relT_resp
#print axioms Found.Gt.relT_res
#print axioms Found.Gt.relT_uniq
#print axioms Found.Gt.WitT
#print axioms Found.Gt.witT_cov
#print axioms Found.Gt.tv_list
