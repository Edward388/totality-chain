/-
  T194 (classifying topos), part 64. found/Gt64 — arrows into an object A
  of the syntactic category are determined by their components: the
  projections π_i : A → [y : ⊤]; elements ρ_i : E → [y : ⊤] whose values
  satisfy A.φ form an arrow ⟨ρ⟩ : E → A with π_i ∘ ⟨ρ⟩ = ρ_i; two arrows
  with equal components are equal.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt63

namespace Found

namespace Gt

open Sh

variable (T : Seq → Prop)

def projA (A : SObj) (i : Nat) (h : i < A.n) : (SynCat T).Hom A U1 :=
  ⟨projF A 1 i, proj_arr T A U1 i h (fun _ _ _ _ => trivial)⟩

/-- reading a projection -/
theorem force_projA (A : SObj) (i : Nat) (h : i < A.n) (N : SModel T) {c : N.D.Ob} (σ : Nat → (N.M.P.obj c).car)
    (y : (N.M.P.obj c).car) :
    force N.K N.M c (extV N.M σ y) (projA T A i h).1 ↔ force N.K N.M c σ A.φ ∧ (N.M.P.obj c).eqv y (σ i) :=
  (force_projF N.K N.M A 1 i σ [y] rfl).trans
    ⟨fun ⟨h1, h2⟩ => ⟨h1, by have q := h2 0 Nat.zero_lt_one; rw [Nat.zero_add] at q; exact q⟩,
     fun ⟨h1, h2⟩ => ⟨h1, fun j hj => match j, hj with
      | 0, _ => by rw [Nat.zero_add]; exact h2
      | j + 1, hj => absurd (Nat.lt_of_succ_lt_succ hj) (Nat.not_lt_zero j)⟩⟩

/-- two arrows into A with equal components are equal -/
theorem arr_ext {A B : SObj} (f g : (SynCat T).Hom B A)
    (h : ∀ i (hi : i < A.n), (SynCat T).heq ((SynCat T).comp f (projA T A i hi)) ((SynCat T).comp g (projA T A i hi))) :
    (SynCat T).heq f g := by
  have dir : ∀ (f g : (SynCat T).Hom B A),
      (∀ i (hi : i < A.n), (SynCat T).heq ((SynCat T).comp f (projA T A i hi)) ((SynCat T).comp g (projA T A i hi))) →
      ∀ (N : SModel T) c (σ : Nat → (N.M.P.obj c).car) ys, lenG ys = A.n →
        force N.K N.M c (extLV N.M σ ys) f.1 → force N.K N.M c (extLV N.M σ ys) g.1 := by
    intro f g h N c σ ys hl ff
    have hB := (f.2.2.1 N c σ ys hl ff).1
    have hA := (f.2.2.1 N c σ ys hl ff).2
    refine force_local N.K N.M N.closed _ _ _ (exN_wit N.K N.M _ A.n σ (g.2.2.2.1 N c σ hB)) (fun d k ⟨ys', hl', fg⟩ => ?_)
    have hyk : lenG (lmapG (N.M.P.map k) ys) = A.n := (len_lmapG _ ys).trans hl
    have ff' := force_resp N.K N.M _ (res_block N.M k σ ys) (force_stable N.K N.M _ k _ ff)
    have hA' := force_resp N.K N.M _ (res_block N.M k σ ys) (force_stable N.K N.M _ k _ hA)
    refine force_resp N.K N.M _ (fun n => (N.M.P.obj d).symm (res_block N.M k σ ys n)) ?_
    refine force_agree N.K N.M _ (A.n + B.n) g.2.1 (agree_blocks N.M _ _ _ _ A.n B.n hl' hyk (fun i hi => ?_)
      (fun _ _ => (N.M.P.obj d).refl _)) fg
    let yi := extLV N.M (resV N.M k σ) (lmapG (N.M.P.map k) ys) i
    have c1 : force N.K N.M d (extV N.M (resV N.M k σ) yi) ((SynCat T).comp f (projA T A i hi)).1 :=
      comp_intro T (Y := A) (Z := U1) (projA T A i hi).2.1 N _ _ [yi] hyk rfl ff'
        ((force_projA T A i hi N _ yi).2 ⟨hA', (N.M.P.obj d).refl _⟩)
    have c2 := (h i hi N d (resV N.M k σ) [yi] rfl).1 c1
    have c3 := comp_elim T g.2 (projA T A i hi).2 N _ ys' [yi] hl' rfl c2 fg
    exact (N.M.P.obj d).symm ((force_projA T A i hi N _ yi).1 c3).2
  exact fun N c σ ys hl => ⟨dir f g h N c σ ys hl, dir g f (fun i hi => (SynCat T).hsymm (h i hi)) N c σ ys hl⟩

/-- the tuple arrow ⟨ρ_0, …, ρ_{n-1}⟩ : E → A -/
def tupF (E A : SObj) (ρ : Nat → (SynCat T).Hom E U1) : GFm := .conj (renG (· + A.n) E.φ) (grK T ρ A.n)

theorem tup_read {E A : SObj} (ρ : Nat → (SynCat T).Hom E U1) (N : SModel T) {c : N.D.Ob}
    (σ : Nat → (N.M.P.obj c).car) (ys : List (N.M.P.obj c).car) (hl : lenG ys = A.n)
    (h : force N.K N.M c (extLV N.M σ ys) (tupF T E A ρ)) :
    force N.K N.M c σ E.φ ∧ ∀ i, i < A.n → force N.K N.M c (extV N.M σ (extLV N.M σ ys i)) (ρ i).1 :=
  ⟨force_eqval N.K N.M (shift_val N.M σ ys A.n hl) E.φ ((force_ren N.K N.M E.φ _ _).1 h.1),
   fun i hi => force_eqval N.K N.M (ρ := extV N.M (fun j => extLV N.M σ ys (j + A.n)) (extLV N.M σ ys i))
     (ρ' := extV N.M σ (extLV N.M σ ys i)) (fun m => match m with
     | 0 => rfl
     | j + 1 => shift_val N.M σ ys A.n hl j) _ ((force_grK T N.K N.M ρ A.n _).1 h.2 i hi)⟩

theorem tup_make {E A : SObj} (ρ : Nat → (SynCat T).Hom E U1) (N : SModel T) {c : N.D.Ob}
    (σ : Nat → (N.M.P.obj c).car) (ys : List (N.M.P.obj c).car) (hl : lenG ys = A.n) (hE : force N.K N.M c σ E.φ)
    (hv : ∀ i, i < A.n → force N.K N.M c (extV N.M σ (extLV N.M σ ys i)) (ρ i).1) :
    force N.K N.M c (extLV N.M σ ys) (tupF T E A ρ) :=
  ⟨(force_ren N.K N.M E.φ _ _).2 (force_eqval N.K N.M (fun i => (shift_val N.M σ ys A.n hl i).symm) E.φ hE),
   (force_grK T N.K N.M ρ A.n _).2 (fun i hi => force_eqval N.K N.M (ρ := extV N.M σ (extLV N.M σ ys i))
     (ρ' := extV N.M (fun j => extLV N.M σ ys (j + A.n)) (extLV N.M σ ys i)) (fun m => match m with
     | 0 => rfl
     | j + 1 => (shift_val N.M σ ys A.n hl j).symm) _ (hv i hi))⟩

theorem tup_arr {E A : SObj} (ρ : Nat → (SynCat T).Hom E U1) (hs : Sem T A.n E ρ A.φ) : IsArr T E A (tupF T E A ρ) := by
  refine ⟨⟨fv_ren E.φ (fun i hi => by rw [Nat.add_comm A.n E.n]; exact Nat.add_lt_add_right hi A.n) E.fv, fv_grK T ρ A.n⟩,
    fun N c σ ys hl h => ?_, fun N c σ hE => ?_, fun N c σ ys ys' hl hl' h h' i hi => ?_⟩
  · have r := tup_read T ρ N σ ys hl h
    exact ⟨r.1, hs N c σ (extLV N.M σ ys) r.1 r.2⟩
  · refine force_local N.K N.M N.closed _ σ _ (cov_tot T N ρ σ hE A.n) (fun d g ⟨w, hw⟩ => ?_)
    have hwl := len_witL N.M w A.n
    exact exN_of N.K N.M _ A.n _ (witL N.M w A.n) hwl (tup_make T ρ N _ _ hwl (force_stable N.K N.M _ g σ hE)
      (fun i hi => by rw [witL_val N.M w A.n _ i hi]; exact hw i hi))
  · exact (ρ i).2.2.2.2 N c σ [_] [_] rfl rfl ((tup_read T ρ N σ ys hl h).2 i hi) ((tup_read T ρ N σ ys' hl' h').2 i hi)
      0 Nat.zero_lt_one

def tupH {E A : SObj} (ρ : Nat → (SynCat T).Hom E U1) (hs : Sem T A.n E ρ A.φ) : (SynCat T).Hom E A :=
  ⟨tupF T E A ρ, tup_arr T ρ hs⟩

theorem tup_proj {E A : SObj} (ρ : Nat → (SynCat T).Hom E U1) (hs : Sem T A.n E ρ A.φ) (i : Nat) (hi : i < A.n) :
    (SynCat T).heq ((SynCat T).comp (tupH T ρ hs) (projA T A i hi)) (ρ i) := by
  intro N c σ ys hl
  match ys, hl with
  | [], hl => exact Nat.noConfusion hl
  | _ :: _ :: _, hl => exact Nat.noConfusion (Nat.succ.inj hl)
  | [y], _ =>
  constructor
  · intro h
    refine force_local N.K N.M N.closed _ _ _ (exN_wit N.K N.M _ A.n _ h) (fun d g ⟨ys', hl', fb⟩ => ?_)
    have b := body_at T (Y := A) (Z := U1) N (projA T A i hi).2.1 g σ [y] rfl ys' hl' fb
    have r := (tup_read T ρ N _ ys' hl' b.1).2 i hi
    have e := ((force_projA T A i hi N _ _).1 b.2).2
    refine force_resp N.K N.M _ (fun n => (N.M.P.obj d).symm (ext_res N.M g σ y n)) ?_
    exact force_resp N.K N.M _ (ρ := extV N.M (resV N.M g σ) (extLV N.M (resV N.M g σ) ys' i))
      (ρ' := extV N.M (resV N.M g σ) (N.M.P.map g y)) (fun n => match n with
        | 0 => (N.M.P.obj d).symm e
        | _ + 1 => (N.M.P.obj d).refl _) r
  · intro h
    have hE := ((ρ i).2.2.1 N c σ [y] rfl h).1
    refine force_local N.K N.M N.closed _ _ _ (exN_wit N.K N.M _ A.n σ ((tup_arr T ρ hs).2.2.1 N c σ hE))
      (fun d g ⟨ys', hl', ft⟩ => ?_)
    have r := tup_read T ρ N _ ys' hl' ft
    have hy := force_resp N.K N.M _ (ext_res N.M g σ y) (force_stable N.K N.M _ g _ h)
    have e := (ρ i).2.2.2.2 N d (resV N.M g σ) [_] [_] rfl rfl hy (r.2 i hi) 0 Nat.zero_lt_one
    have hA := ((tup_arr T ρ hs).2.1 N d _ ys' hl' ft).2
    refine force_resp N.K N.M _ (fun n => (N.M.P.obj d).symm (ext_res N.M g σ y n)) ?_
    exact comp_intro T (Y := A) (Z := U1) (projA T A i hi).2.1 N _ ys' [_] hl' rfl ft
      ((force_projA T A i hi N _ _).2 ⟨hA, e⟩)

end Gt

end Found

#print axioms Found.Gt.force_projA
#print axioms Found.Gt.arr_ext
#print axioms Found.Gt.tup_arr
#print axioms Found.Gt.tup_proj
#print axioms Found.Gt.tup_read
#print axioms Found.Gt.tup_make
