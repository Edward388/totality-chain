/-
  T194 (classifying topos), part 20. found/Gt20 — pullback objects in the
  syntactic category: for θ : B → A and f : A' → A, the object
  P = {x̄' x̄ . ∃ȳ (θ(x̄, ȳ) ∧ f(x̄', ȳ))} (A'-block first, B-block after);
  forcing P at a valuation means: locally there are ȳ with θ(B-part, ȳ)
  and f(A'-part, ȳ).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt19

namespace Found

namespace Gt

open Sh

variable {C : ECat.{0, 0}} (J : GTop C) (M : @GStr C)

/-- θ renamed into the pullback context -/
theorem val_θP {c : C.Ob} (ρ : Nat → (M.P.obj c).car) (ys : List (M.P.obj c).car) (m k : Nat) (hm : lenG ys = m) :
    ∀ i, extLV M ρ ys (σθ m k i) = extLV M (fun j => ρ (j + k)) ys i := fun i => by
  unfold σθ
  match Nat.decLt i m with
  | isTrue h => exact extLV_lt M _ _ ys i (by rw [hm]; exact h)
  | isFalse h =>
    match not_lt_split h with
    | ⟨j, e⟩ =>
      subst e
      show extLV M ρ ys (j + m + k) = extLV M (fun j => ρ (j + k)) ys (j + m)
      rw [Nat.add_right_comm, shift_val M ρ ys m hm, shift_val M _ ys m hm]

theorem allLtG_mono {k j : Nat} (h : k ≤ j) : (l : List Nat) → AllLtG k l → AllLtG j l
  | [], _ => trivial
  | _ :: l, hl => ⟨Nat.lt_of_lt_of_le hl.1 h, allLtG_mono h l hl.2⟩

theorem fvg_mono : (φ : GFm) → {k j : Nat} → FVg k φ → k ≤ j → FVg j φ
  | .atom _ l, _, _, h, hle => allLtG_mono hle l h
  | .eq _ _, _, _, h, hle => ⟨Nat.lt_of_lt_of_le h.1 hle, Nat.lt_of_lt_of_le h.2 hle⟩
  | .top, _, _, _, _ => trivial
  | .conj a b, _, _, h, hle => ⟨fvg_mono a h.1 hle, fvg_mono b h.2 hle⟩
  | .sup φ, _, _, h, hle => fun n => fvg_mono (φ n) (h n) hle
  | .ex φ, _, _, h, hle => fvg_mono φ h (Nat.succ_le_succ hle)

variable (T : Seq → Prop)

def pbF (A A' : SObj) (θ f : GFm) : GFm := exN A.n (.conj (renG (σθ A.n A'.n) θ) f)

theorem fv_pb {A A' B : SObj} {θ f : GFm} (hθ : IsArr T B A θ) (hf : IsArr T A' A f) :
    FVg (A'.n + B.n) (pbF A A' θ f) := by
  apply fv_exN A.n
  refine ⟨fv_ren θ (fun i hi => ?_) hθ.1, fvg_mono f hf.1 ?_⟩
  · unfold σθ
    match Nat.decLt i A.n with
    | isTrue h => exact Nat.lt_of_lt_of_le h (Nat.le_add_left _ _)
    | isFalse h => match not_lt_split h with
      | ⟨j, e⟩ =>
        subst e
        have hj : j < B.n := Nat.lt_of_add_lt_add_right (by rw [Nat.add_comm A.n B.n] at hi; exact hi)
        show j + A.n + A'.n < A'.n + B.n + A.n
        rw [Nat.add_right_comm, Nat.add_comm (j + A'.n) A.n, Nat.add_comm A'.n B.n, Nat.add_comm (B.n + A'.n) A.n,
          ← Nat.add_assoc, ← Nat.add_assoc]
        exact Nat.add_lt_add_right (Nat.add_lt_add_left hj A.n) A'.n
  · show A.n + A'.n ≤ A'.n + B.n + A.n
    rw [Nat.add_comm A.n A'.n, Nat.add_assoc]
    exact Nat.add_le_add_left (Nat.le_add_left _ _) A'.n

section PB

variable {A A' B : SObj} {θ f : GFm} (hθ : IsArr T B A θ) (hf : IsArr T A' A f)

def pbObj : SObj := ⟨A'.n + B.n, pbF A A' θ f, fv_pb T hθ hf⟩

/-- the body of the pullback formula at a stage -/
theorem pb_body (N : SModel T) {d : N.D.Ob} (ρ : Nat → (N.M.P.obj d).car) (ys : List (N.M.P.obj d).car)
    (hl : lenG ys = A.n) :
    force N.K N.M d (extLV N.M ρ ys) (.conj (renG (σθ A.n A'.n) θ) f) ↔
      force N.K N.M d (extLV N.M (fun j => ρ (j + A'.n)) ys) θ ∧ force N.K N.M d (extLV N.M ρ ys) f := by
  have e := val_θP N.M ρ ys A.n A'.n hl
  exact ⟨fun ⟨h1, h2⟩ => ⟨force_eqval N.K N.M e θ ((force_ren N.K N.M θ _ _).1 h1), h2⟩,
    fun ⟨h1, h2⟩ => ⟨(force_ren N.K N.M θ _ _).2 (force_eqval N.K N.M (fun i => (e i).symm) θ h1), h2⟩⟩

include hf in
theorem pb_A' : ∀ (N : SModel T) c (ρ : Nat → (N.M.P.obj c).car), force N.K N.M c ρ (pbF A A' θ f) →
    force N.K N.M c (fun i => ρ (i + 0)) A'.φ := fun N _ ρ h =>
  force_local N.K N.M N.closed A'.φ _ _ (exN_wit N.K N.M _ A.n ρ h) (fun d g ⟨ys, hl, fb⟩ =>
    (hf.2.1 N d (resV N.M g ρ) ys hl ((pb_body T N (resV N.M g ρ) ys hl).1 fb).2).1)

include hθ in
theorem pb_B : ∀ (N : SModel T) c (ρ : Nat → (N.M.P.obj c).car), force N.K N.M c ρ (pbF A A' θ f) →
    force N.K N.M c (fun i => ρ (i + A'.n)) B.φ := fun N _ ρ h =>
  force_local N.K N.M N.closed B.φ _ _ (exN_wit N.K N.M _ A.n ρ h) (fun d g ⟨ys, hl, fb⟩ =>
    (hθ.2.1 N d (fun j => resV N.M g ρ (j + A'.n)) ys hl ((pb_body T N (resV N.M g ρ) ys hl).1 fb).1).1)

theorem pi1_arr : IsArr T (pbObj T hθ hf) A' (projF (pbObj T hθ hf) A'.n 0) :=
  proj_arr T (pbObj T hθ hf) A' 0 (by show 0 + A'.n ≤ A'.n + B.n; rw [Nat.zero_add]; exact Nat.le_add_right _ _)
    (pb_A' T hf)

theorem pi2_arr : IsArr T (pbObj T hθ hf) B (projF (pbObj T hθ hf) B.n A'.n) :=
  proj_arr T (pbObj T hθ hf) B A'.n (Nat.le_refl _) (pb_B T hθ)

end PB

end Gt

end Found

#print axioms Found.Gt.fv_pb
#print axioms Found.Gt.pb_body
#print axioms Found.Gt.pi1_arr
#print axioms Found.Gt.pi2_arr
#print axioms Found.Gt.val_θP
#print axioms Found.Gt.allLtG_mono
#print axioms Found.Gt.fvg_mono
#print axioms Found.Gt.pb_A'
#print axioms Found.Gt.pb_B
