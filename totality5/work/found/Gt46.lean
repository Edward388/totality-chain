/-
  T194 (classifying topos), part 46. found/Gt46 — the interpretation of an
  object of the syntactic category in a sheaf model N: F_N(A) = [[A.φ]],
  the sheaf of A.n-tuples (bounded functions) that satisfy A.φ at every
  later stage. It is a presheaf and (gluing coordinatewise) a sheaf.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt45

namespace Found

namespace Gt

open Sh

variable {T : Seq → Prop} (N : SModel T)

/-- n-tuples at a stage -/
def Tup (n : Nat) (c : N.D.Ob) : Type := (i : Nat) → i < n → (N.M.P.obj c).car

/-- a tuple in front of a valuation -/
def tv {n : Nat} {c : N.D.Ob} (ρ : Nat → (N.M.P.obj c).car) (t : Tup N n c) (i : Nat) : (N.M.P.obj c).car :=
  match Nat.decLt i n with
  | isTrue h => t i h
  | isFalse _ => ρ (subN i n)

theorem tv_lt {n : Nat} {c : N.D.Ob} (ρ : Nat → (N.M.P.obj c).car) (t : Tup N n c) {i : Nat} (h : i < n) :
    tv N ρ t i = t i h := by
  unfold tv
  match Nat.decLt i n with
  | isTrue _ => rfl
  | isFalse h' => exact absurd h h'

theorem tv_ge {n : Nat} {c : N.D.Ob} (ρ : Nat → (N.M.P.obj c).car) (t : Tup N n c) (j : Nat) :
    tv N ρ t (j + n) = ρ j := by
  unfold tv
  match Nat.decLt (j + n) n with
  | isTrue h' => exact absurd h' (Nat.not_lt_of_le (Nat.le_add_left n j))
  | isFalse _ => show ρ (subN (j + n) n) = ρ j; rw [subN_add]

theorem tv_eqv {n : Nat} {c : N.D.Ob} {ρ ρ' : Nat → (N.M.P.obj c).car} {t t' : Tup N n c}
    (h1 : ∀ i (h : i < n), (N.M.P.obj c).eqv (t i h) (t' i h)) (h2 : ∀ j, (N.M.P.obj c).eqv (ρ j) (ρ' j)) :
    ∀ i, (N.M.P.obj c).eqv (tv N ρ t i) (tv N ρ' t' i) := fun i =>
  match Nat.decLt i n with
  | isTrue h => by rw [tv_lt N ρ t h, tv_lt N ρ' t' h]; exact h1 i h
  | isFalse h => match not_lt_split h with
    | ⟨j, e⟩ => by subst e; rw [tv_ge, tv_ge]; exact h2 j

def resT {n : Nat} {c d : N.D.Ob} (f : N.D.Hom d c) (t : Tup N n c) : Tup N n d := fun i h => N.M.P.map f (t i h)

theorem res_tv {n : Nat} {c d : N.D.Ob} (f : N.D.Hom d c) (ρ : Nat → (N.M.P.obj c).car) (t : Tup N n c) :
    ∀ i, resV N.M f (tv N ρ t) i = tv N (resV N.M f ρ) (resT N f t) i := fun i =>
  match Nat.decLt i n with
  | isTrue h => by
    show N.M.P.map f (tv N ρ t i) = _
    rw [tv_lt N ρ t h, tv_lt N _ _ h]; rfl
  | isFalse h => match not_lt_split h with
    | ⟨j, e⟩ => by
      subst e
      show N.M.P.map f (tv N ρ t (j + n)) = _
      rw [tv_ge, tv_ge]; rfl

/-- t satisfies φ at every later stage -/
def SatT (A : SObj) {c : N.D.Ob} (t : Tup N A.n c) : Prop :=
  ∀ d (f : N.D.Hom d c) (ρ : Nat → (N.M.P.obj d).car), force N.K N.M d (tv N ρ (resT N f t)) A.φ

/-- the presheaf [[A.φ]] -/
def FP (A : SObj) : Psh.{0, 0, 0} N.D where
  obj c := ⟨{t : Tup N A.n c // SatT N A t}, fun x y => ∀ i (h : i < A.n), (N.M.P.obj c).eqv (x.1 i h) (y.1 i h),
    fun _ _ _ => (N.M.P.obj c).refl _, fun h i hi => (N.M.P.obj c).symm (h i hi),
    fun h k i hi => (N.M.P.obj c).trans (h i hi) (k i hi)⟩
  map f x := ⟨resT N f x.1, fun e g ρ => force_resp N.K N.M A.φ
    (tv_eqv N (fun i h => N.M.P.map_comp g f (x.1 i h)) (fun _ => (N.M.P.obj e).refl _))
    (x.2 e (N.D.comp g f) ρ)⟩
  map_eqv f _ _ h i hi := N.M.P.map_eqv f (h i hi)
  map_resp x h i hi := N.M.P.map_resp (x.1 i hi) h
  map_id _ x i hi := N.M.P.map_id _ (x.1 i hi)
  map_comp f g x i hi := N.M.P.map_comp f g (x.1 i hi)

theorem fp_sheaf (Kc : CP.Classical') (A : SObj) : IsSheaf N.K (FP N A) := by
  intro c S hS m
  let mi : (i : Nat) → i < A.n → MFam N.M.P S := fun i h =>
    ⟨fun f hf => (m.x f hf).1 i h, fun hf hf' e => m.resp hf hf' e i h, fun f hf g => m.compat f hf g i h⟩
  have ex : ∀ i (h : i < A.n), ∃ a, Amalg N.M.P (mi i h) a := fun i h => (N.sheaf c S hS (mi i h)).1
  let a : Tup N A.n c := fun i h => Kc.ch _ (ex i h)
  have ha : ∀ i (h : i < A.n), Amalg N.M.P (mi i h) (a i h) := fun i h => Kc.ch_spec _ (ex i h)
  have sat : SatT N A a := fun d f ρ =>
    force_local N.K N.M N.closed A.φ _ (pullS f S) (N.K.pull f hS) (fun e g hg => by
      have hx := (m.x (N.D.comp g f) hg).2 e (N.D.id e) (resV N.M g ρ)
      have h1 : force N.K N.M e (tv N (resV N.M g ρ) (resT N g (resT N f a))) A.φ :=
        force_resp N.K N.M A.φ (tv_eqv N (fun i h => (N.M.P.obj e).trans (N.M.P.map_id e _)
          ((N.M.P.obj e).trans ((N.M.P.obj e).symm (ha i h e (N.D.comp g f) hg)) (N.M.P.map_comp g f (a i h))))
          (fun _ => (N.M.P.obj e).refl _)) hx
      exact force_eqval N.K N.M (fun i => (res_tv N g ρ (resT N f a) i).symm) A.φ h1)
  exact ⟨⟨⟨a, sat⟩, fun d f hf i h => ha i h d f hf⟩,
    fun b b' hb hb' i h => (N.sheaf c S hS (mi i h)).2 (b.1 i h) (b'.1 i h)
      (fun d f hf => hb d f hf i h) (fun d f hf => hb' d f hf i h)⟩

/-- the sheaf [[A.φ]] -/
def FSh (Kc : CP.Classical') (A : SObj) : (ShCat N.K).Ob := ⟨FP N A, fp_sheaf N Kc A⟩

end Gt

end Found

#print axioms Found.Gt.tv_eqv
#print axioms Found.Gt.res_tv
#print axioms Found.Gt.FP
#print axioms Found.Gt.fp_sheaf
#print axioms Found.Gt.tv_lt
#print axioms Found.Gt.tv_ge
