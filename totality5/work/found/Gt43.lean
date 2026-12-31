/-
  T194 (classifying topos), part 43. found/Gt43 — the witness object for
  ∃: in context (y, x̄), A.φ(x̄) ∧ ∃v̄ (graph(v̄, x̄) ∧ φ(y, v̄)); renamings
  skipping y and moving y in front of v̄; reading the body; reading
  projection arrows.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt42

namespace Found

namespace Gt

open Sh

def skipY (k i : Nat) : Nat :=
  match Nat.decLt i k with
  | isTrue _ => i
  | isFalse _ => i + 1

theorem skip_lt {k i : Nat} (h : i < k) : skipY k i = i := by
  unfold skipY
  match Nat.decLt i k with
  | isTrue _ => rfl
  | isFalse h' => exact absurd h h'

theorem skip_ge (k j : Nat) : skipY k (j + k) = j + k + 1 := by
  unfold skipY
  match Nat.decLt (j + k) k with
  | isTrue h' => exact absurd h' (Nat.not_lt_of_le (Nat.le_add_left k j))
  | isFalse _ => rfl

def swapY (k : Nat) : Nat → Nat
  | 0 => k
  | i + 1 => i

theorem fv_skip (k n : Nat) : ∀ i, i < k + n → skipY k i < (1 + n) + k := fun i hi =>
  match Nat.decLt i k with
  | isTrue h => by rw [skip_lt h]; exact Nat.lt_of_lt_of_le h (Nat.le_add_left k _)
  | isFalse h => match not_lt_split h with
    | ⟨j, e⟩ => by
      subst e
      rw [skip_ge k j, Nat.add_right_comm j k 1, Nat.add_comm 1 n]
      have hj : j < n := Nat.lt_of_add_lt_add_right (by rw [Nat.add_comm k n] at hi; exact hi)
      exact Nat.add_lt_add_right (Nat.succ_lt_succ hj) k

theorem fv_swap (k n : Nat) : ∀ i, i < k + 1 → swapY k i < (1 + n) + k
  | 0, _ => Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (by rw [Nat.add_comm (1 + n) k, ← Nat.add_assoc]; exact Nat.le_add_right _ _)
  | i + 1, h => Nat.lt_of_lt_of_le (Nat.lt_of_succ_lt_succ h) (Nat.le_add_left k _)

variable (T : Seq → Prop)

def exBody {A : SObj} (ρ : Nat → (SynCat T).Hom A U1) (k : Nat) (φ : GFm) : GFm :=
  .conj (renG (skipY k) (grK T ρ k)) (renG (swapY k) φ)

def exF {A : SObj} (ρ : Nat → (SynCat T).Hom A U1) (k : Nat) (φ : GFm) : GFm :=
  .conj (renG (· + 1) A.φ) (exN k (exBody T ρ k φ))

theorem fv_exF {A : SObj} (ρ : Nat → (SynCat T).Hom A U1) (k : Nat) (φ : GFm) (hφ : FVg (k + 1) φ) :
    FVg (1 + A.n) (exF T ρ k φ) :=
  ⟨fv_ren A.φ (fun i hi => by rw [Nat.add_comm 1 A.n]; exact Nat.succ_lt_succ hi) A.fv,
   fv_exN k ⟨fv_ren _ (fv_skip k A.n) (fv_grK T ρ k), fv_ren φ (fv_swap k A.n) hφ⟩⟩

/-- the witness object -/
def exO {A : SObj} (ρ : Nat → (SynCat T).Hom A U1) (k : Nat) (φ : GFm) (hφ : FVg (k + 1) φ) : SObj :=
  ⟨1 + A.n, exF T ρ k φ, fv_exF T ρ k φ hφ⟩

section V

variable {C : ECat.{0, 0}} (J : GTop C) (M : @GStr C)

theorem force_exBody {A : SObj} (ρ : Nat → (SynCat T).Hom A U1) (k : Nat) (φ : GFm) {c : C.Ob}
    (σE : Nat → (M.P.obj c).car) (ws : List (M.P.obj c).car) (hwl : lenG ws = k) :
    force J M c (extLV M σE ws) (exBody T ρ k φ) ↔
      (∀ i, i < k → force J M c (extV M (fun j => σE (j + 1)) (extLV M σE ws i)) (ρ i).1) ∧
      force J M c (extV M (extLV M σE ws) (σE 0)) φ := by
  let W := extLV M σE ws
  have eG : force J M c W (renG (skipY k) (grK T ρ k)) ↔ ∀ i, i < k → force J M c (extV M (fun j => σE (j + 1)) (W i)) (ρ i).1 :=
    (force_ren J M _ _ W).trans ((force_grK T J M ρ k _).trans
      ⟨fun h i hi => force_eqval J M (ρ := extV M (fun j => W (skipY k (j + k))) (W (skipY k i)))
          (ρ' := extV M (fun j => σE (j + 1)) (W i)) (fun m => match m with
            | 0 => by show W (skipY k i) = W i; rw [skip_lt hi]
            | j + 1 => by
              show W (skipY k (j + k)) = σE (j + 1)
              rw [skip_ge k j, Nat.add_right_comm j k 1]
              exact shift_val M σE ws k hwl (j + 1)) _ (h i hi),
       fun h i hi => force_eqval J M (ρ := extV M (fun j => σE (j + 1)) (W i))
          (ρ' := extV M (fun j => W (skipY k (j + k))) (W (skipY k i))) (fun m => match m with
            | 0 => by show W i = W (skipY k i); rw [skip_lt hi]
            | j + 1 => by
              show σE (j + 1) = W (skipY k (j + k))
              rw [skip_ge k j, Nat.add_right_comm j k 1]
              exact (shift_val M σE ws k hwl (j + 1)).symm) _ (h i hi)⟩)
  have eP : force J M c W (renG (swapY k) φ) ↔ force J M c (extV M W (σE 0)) φ :=
    (force_ren J M _ _ W).trans
      ⟨fun h => force_eqval J M (ρ := fun m => W (swapY k m)) (ρ' := extV M W (σE 0)) (fun m => match m with
          | 0 => by
            show W k = σE 0
            have q := shift_val M σE ws k hwl 0
            rw [Nat.zero_add] at q
            exact q
          | _ + 1 => rfl) φ h,
       fun h => force_eqval J M (ρ := extV M W (σE 0)) (ρ' := fun m => W (swapY k m)) (fun m => match m with
          | 0 => by
            show σE 0 = W k
            have q := shift_val M σE ws k hwl 0
            rw [Nat.zero_add] at q
            exact q.symm
          | _ + 1 => rfl) φ h⟩
  exact ⟨fun ⟨h1, h2⟩ => ⟨eG.1 h1, eP.1 h2⟩, fun ⟨h1, h2⟩ => ⟨eG.2 h1, eP.2 h2⟩⟩

theorem force_projF (P : SObj) (q o : Nat) {c : C.Ob} (σ : Nat → (M.P.obj c).car) (ys : List (M.P.obj c).car)
    (hl : lenG ys = q) :
    force J M c (extLV M σ ys) (projF P q o) ↔
      force J M c σ P.φ ∧ ∀ i, i < q → (M.P.obj c).eqv (extLV M σ ys i) (σ (i + o)) := by
  have e : ∀ i, extLV M σ ys (i + (q + o)) = σ (i + o) := fun i => by
    rw [← Nat.add_assoc, Nat.add_right_comm i q o]; exact shift_val M σ ys q hl (i + o)
  constructor
  · intro ⟨h1, h2⟩
    refine ⟨force_eqval J M (shift_val M σ ys q hl) P.φ ((force_ren J M P.φ _ _).1 h1), fun i hi => ?_⟩
    have q' := (force_eqOff J M q (q + o) _).1 h2 i hi
    rw [e i] at q'
    exact q'
  · intro ⟨h1, h2⟩
    refine ⟨(force_ren J M P.φ _ _).2 (force_eqval J M (fun i => (shift_val M σ ys q hl i).symm) P.φ h1),
      (force_eqOff J M q (q + o) _).2 (fun i hi => ?_)⟩
    rw [e i]
    exact h2 i hi

end V

section P

variable {A : SObj} (ρ : Nat → (SynCat T).Hom A U1) (k : Nat) (φ : GFm) (hφ : FVg (k + 1) φ)

def πY : (SynCat T).Hom (exO T ρ k φ hφ) U1 :=
  ⟨projF (exO T ρ k φ hφ) 1 0, proj_arr T (exO T ρ k φ hφ) U1 0
    (show 0 + 1 ≤ 1 + A.n by rw [Nat.zero_add]; exact Nat.le_add_right 1 A.n) (fun _ _ _ _ => trivial)⟩

def πA : (SynCat T).Hom (exO T ρ k φ hφ) A :=
  ⟨projF (exO T ρ k φ hφ) A.n 1, proj_arr T (exO T ρ k φ hφ) A 1 (Nat.le_refl _)
    (fun N _ _ h => (force_ren N.K N.M A.φ _ _).1 h.1)⟩

end P

end Gt

end Found

#print axioms Found.Gt.fv_exF
#print axioms Found.Gt.force_exBody
#print axioms Found.Gt.force_projF
#print axioms Found.Gt.πY
#print axioms Found.Gt.πA
#print axioms Found.Gt.skip_lt
#print axioms Found.Gt.skip_ge
#print axioms Found.Gt.fv_skip
#print axioms Found.Gt.fv_swap
