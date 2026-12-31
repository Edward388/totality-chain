/-
  T194 (classifying topos), part 14. found/Gt14 — the syntactic category
  of a geometric theory T, read semantically (truth in all sheaf models):
  * objects: formulas in context {x̄ . φ} (free variables below the length);
  * arrows {x̄ . φ} → {ȳ . ψ}: formulas θ(x̄, ȳ) (targets ȳ newest) that are
    T-functional: θ implies φ(x̄) and ψ(ȳ), φ implies ∃ȳ θ, and θ is
    single-valued in ȳ;
  * the identity arrow φ(x̄) ∧ ȳ = x̄.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt13

namespace Found

namespace Gt

open Sh

theorem allLt_ren {k k' : Nat} {σ : Nat → Nat} (hσ : ∀ i, i < k → σ i < k') : (l : List Nat) → AllLtG k l →
    AllLtG k' (lmapG σ l)
  | [], _ => trivial
  | _ :: l, h => ⟨hσ _ h.1, allLt_ren hσ l h.2⟩

theorem fv_ren : (φ : GFm) → {k k' : Nat} → {σ : Nat → Nat} → (∀ i, i < k → σ i < k') → FVg k φ → FVg k' (renG σ φ)
  | .atom _ l, _, _, _, hσ, h => allLt_ren hσ l h
  | .eq _ _, _, _, _, hσ, h => ⟨hσ _ h.1, hσ _ h.2⟩
  | .top, _, _, _, _, _ => trivial
  | .conj a b, _, _, _, hσ, h => ⟨fv_ren a hσ h.1, fv_ren b hσ h.2⟩
  | .sup φ, _, _, _, hσ, h => fun n => fv_ren (φ n) hσ (h n)
  | .ex φ, _, _, σ, hσ, h => fv_ren φ (σ := upR σ) (fun i hi => match i, hi with
      | 0, _ => Nat.zero_lt_succ _
      | i + 1, hi => Nat.succ_lt_succ (hσ i (Nat.lt_of_succ_lt_succ hi))) h

theorem fv_conjG (k : Nat) : (l : List GFm) → (∀ x, x ∈ l → FVg k x) → FVg k (conjG l)
  | [], _ => trivial
  | a :: l, h => ⟨h a (.head _), fv_conjG k l (fun x m => h x (.tail _ m))⟩

theorem fv_eqBlock (n : Nat) : FVg (n + n) (eqBlock n) :=
  fv_conjG _ _ (fun x hx => match mem_lmapG _ hx with
    | ⟨i, hi, e⟩ => by
      rw [e]
      have h := mem_rangeG n i hi
      exact ⟨Nat.lt_of_lt_of_le h (Nat.le_add_right n n), Nat.add_lt_add_right h n⟩)

variable (T : Seq → Prop)

structure SObj where
  n : Nat
  φ : GFm
  fv : FVg n φ

/-- θ is a T-functional relation from A to B -/
def IsArr (A B : SObj) (θ : GFm) : Prop :=
  FVg (B.n + A.n) θ ∧
  (∀ (N : SModel T) c (ρ : Nat → (N.M.P.obj c).car) ys, lenG ys = B.n →
    force N.K N.M c (extLV N.M ρ ys) θ → force N.K N.M c ρ A.φ ∧ force N.K N.M c (extLV N.M ρ ys) B.φ) ∧
  (∀ (N : SModel T) c (ρ : Nat → (N.M.P.obj c).car), force N.K N.M c ρ A.φ → force N.K N.M c ρ (exN B.n θ)) ∧
  (∀ (N : SModel T) c (ρ : Nat → (N.M.P.obj c).car) ys ys', lenG ys = B.n → lenG ys' = B.n →
    force N.K N.M c (extLV N.M ρ ys) θ → force N.K N.M c (extLV N.M ρ ys') θ →
    ∀ i, i < B.n → (N.M.P.obj c).eqv (extLV N.M ρ ys i) (extLV N.M ρ ys' i))

def idF (A : SObj) : GFm := .conj (renG (· + A.n) A.φ) (eqBlock A.n)

theorem shift_val {D : ECat.{0, 0}} (M : @GStr D) {c : D.Ob} (ρ : Nat → (M.P.obj c).car) (ys : List (M.P.obj c).car)
    (n : Nat) (hl : lenG ys = n) : ∀ i, extLV M ρ ys (i + n) = ρ i := fun i => by
  rw [← hl]; exact extLV_off M ρ ys i

theorem id_arr (A : SObj) : IsArr T A A (idF A) := by
  refine ⟨⟨fv_ren A.φ (fun i hi => Nat.add_lt_add_right hi A.n) A.fv, fv_eqBlock A.n⟩, ?_, ?_, ?_⟩
  · intro N c ρ ys hl ⟨h1, h2⟩
    have hφ : force N.K N.M c ρ A.φ :=
      force_eqval N.K N.M (shift_val N.M ρ ys A.n hl) A.φ ((force_ren N.K N.M A.φ _ _).1 h1)
    have eb := (force_eqBlock N.K N.M A.n _).1 h2
    refine ⟨hφ, force_agree N.K N.M A.φ A.n A.fv (fun i hi => ?_) hφ⟩
    have e := eb i hi
    rw [shift_val N.M ρ ys A.n hl i] at e
    exact (N.M.P.obj c).symm e
  · intro N c ρ hφ
    refine exN_of N.K N.M _ A.n ρ (witL N.M ρ A.n) (len_witL N.M ρ A.n) ⟨?_, ?_⟩
    · exact (force_ren N.K N.M A.φ _ _).2 (force_eqval N.K N.M
        (fun i => (shift_val N.M ρ (witL N.M ρ A.n) A.n (len_witL N.M ρ A.n) i).symm) A.φ hφ)
    · refine (force_eqBlock N.K N.M A.n _).2 (fun i hi => ?_)
      rw [witL_val N.M ρ A.n ρ i hi, shift_val N.M ρ (witL N.M ρ A.n) A.n (len_witL N.M ρ A.n) i]
      exact (N.M.P.obj c).refl _
  · intro N c ρ ys ys' hl hl' ⟨_, e1⟩ ⟨_, e2⟩ i hi
    have a1 := (force_eqBlock N.K N.M A.n _).1 e1 i hi
    have a2 := (force_eqBlock N.K N.M A.n _).1 e2 i hi
    rw [shift_val N.M ρ ys A.n hl i] at a1
    rw [shift_val N.M ρ ys' A.n hl' i] at a2
    exact (N.M.P.obj c).trans a1 ((N.M.P.obj c).symm a2)

end Gt

end Found

#print axioms Found.Gt.fv_ren
#print axioms Found.Gt.fv_eqBlock
#print axioms Found.Gt.id_arr
#print axioms Found.Gt.allLt_ren
#print axioms Found.Gt.fv_conjG
#print axioms Found.Gt.shift_val
