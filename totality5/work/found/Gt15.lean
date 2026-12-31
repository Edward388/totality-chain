/-
  T194 (classifying topos), part 15. found/Gt15 — the composite of
  syntactic arrows θ : {x̄.φ} → {ȳ.ψ} (|ȳ| = m) and η : {ȳ.ψ} → {z̄.χ}
  (|z̄| = k) is ∃ȳ (θ(x̄, ȳ) ∧ η(ȳ, z̄)); after the renamings, forcing the
  body at (ρ, z̄, ȳ) is forcing θ at (ρ, ȳ) and η at (ȳ, z̄).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt14

namespace Found

namespace Gt

open Sh

def subK : Nat → Nat → Nat
  | 0, i => i
  | _ + 1, 0 => 0
  | k + 1, i + 1 => subK k i

def subN (i k : Nat) : Nat := subK k i

theorem subN_add (j : Nat) : (k : Nat) → subN (j + k) k = j
  | 0 => rfl
  | k + 1 => subN_add j k

def σθ (m k : Nat) (i : Nat) : Nat :=
  match Nat.decLt i m with
  | isTrue _ => i
  | isFalse _ => i + k

def ση (m k : Nat) (i : Nat) : Nat :=
  match Nat.decLt i k with
  | isTrue _ => i + m
  | isFalse _ => subN i k

def compF (m k : Nat) (θ η : GFm) : GFm := exN m (.conj (renG (σθ m k) θ) (renG (ση m k) η))

theorem not_lt_split {i m : Nat} (h : ¬ i < m) : ∃ j, i = j + m :=
  match le_split (Nat.le_of_not_lt h) with
  | ⟨j, e⟩ => ⟨j, e.trans (Nat.add_comm m j)⟩
where
  le_split {a b : Nat} (hle : a ≤ b) : ∃ j, b = a + j := by
    induction hle with
    | refl => exact ⟨0, rfl⟩
    | step _ ih => match ih with | ⟨j, e⟩ => exact ⟨j + 1, by rw [e]; rfl⟩

variable {C : ECat.{0, 0}} (J : GTop C) (M : @GStr C)

theorem val_θ {c : C.Ob} (ρ : Nat → (M.P.obj c).car) (zs ys : List (M.P.obj c).car) (m k : Nat)
    (hm : lenG ys = m) (hk : lenG zs = k) :
    ∀ i, extLV M (extLV M ρ zs) ys (σθ m k i) = extLV M ρ ys i := fun i => by
  unfold σθ
  match Nat.decLt i m with
  | isTrue h => exact extLV_lt M _ _ ys i (by rw [hm]; exact h)
  | isFalse h =>
    match not_lt_split h with
    | ⟨j, e⟩ =>
      subst e
      show extLV M (extLV M ρ zs) ys (j + m + k) = extLV M ρ ys (j + m)
      rw [Nat.add_right_comm, shift_val M (extLV M ρ zs) ys m hm, shift_val M ρ zs k hk, shift_val M ρ ys m hm]

theorem val_η {c : C.Ob} (ρ : Nat → (M.P.obj c).car) (zs ys : List (M.P.obj c).car) (m k : Nat)
    (hm : lenG ys = m) (hk : lenG zs = k) :
    ∀ i, i < k + m → extLV M (extLV M ρ zs) ys (ση m k i) = extLV M (extLV M ρ ys) zs i := fun i hi => by
  unfold ση
  match Nat.decLt i k with
  | isTrue h =>
    show extLV M (extLV M ρ zs) ys (i + m) = extLV M (extLV M ρ ys) zs i
    rw [shift_val M (extLV M ρ zs) ys m hm]
    exact extLV_lt M _ _ zs i (by rw [hk]; exact h)
  | isFalse h =>
    match not_lt_split h with
    | ⟨j, e⟩ =>
      subst e
      show extLV M (extLV M ρ zs) ys (subN (j + k) k) = extLV M (extLV M ρ ys) zs (j + k)
      rw [subN_add, shift_val M (extLV M ρ ys) zs k hk]
      have hj : j < m := Nat.lt_of_add_lt_add_right (by rw [Nat.add_comm k m] at hi; exact hi)
      exact extLV_lt M _ _ ys j (by rw [hm]; exact hj)

/-- forcing the body of the composite -/
theorem force_body (θ η : GFm) (m k : Nat) (hη : FVg (k + m) η) {c : C.Ob} (ρ : Nat → (M.P.obj c).car)
    (zs ys : List (M.P.obj c).car) (hm : lenG ys = m) (hk : lenG zs = k) :
    force J M c (extLV M (extLV M ρ zs) ys) (.conj (renG (σθ m k) θ) (renG (ση m k) η)) ↔
      force J M c (extLV M ρ ys) θ ∧ force J M c (extLV M (extLV M ρ ys) zs) η := by
  have eθ := val_θ M ρ zs ys m k hm hk
  have eη := val_η M ρ zs ys m k hm hk
  constructor
  · intro ⟨h1, h2⟩
    exact ⟨force_eqval J M eθ θ ((force_ren J M θ _ _).1 h1),
      force_agree J M η (k + m) hη (fun i hi => by rw [eη i hi]; exact (M.P.obj c).refl _)
        ((force_ren J M η _ _).1 h2)⟩
  · intro ⟨h1, h2⟩
    exact ⟨(force_ren J M θ _ _).2 (force_eqval J M (fun i => (eθ i).symm) θ h1),
      (force_ren J M η _ _).2 (force_agree J M η (k + m) hη (fun i hi => by rw [eη i hi]; exact (M.P.obj c).refl _) h2)⟩

end Gt

end Found

#print axioms Found.Gt.val_θ
#print axioms Found.Gt.val_η
#print axioms Found.Gt.force_body
#print axioms Found.Gt.subN_add
#print axioms Found.Gt.not_lt_split
