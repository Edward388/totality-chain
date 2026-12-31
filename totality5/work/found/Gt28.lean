/-
  T194 (classifying topos), part 28. found/Gt28 — the disjuncts of the
  gluing formula: forcing F_n(x̄, ȳ) ∧ m_n(x̄, z̄) in the glued context is
  forcing F_n and m_n in their own contexts; free variables of glF.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt27

namespace Found

namespace Gt

open Sh

variable {C : ECat.{0, 0}} (J : GTop C) (M : @GStr C)

theorem disj_iff (a b k : Nat) (φF φM : GFm) (hF : FVg (a + b) φF) (hM : FVg (k + b) φM) {c : C.Ob}
    (ρ : Nat → (M.P.obj c).car) (zs xs : List (M.P.obj c).car) (hk : lenG zs = k) (hb : lenG xs = b) :
    force J M c (extLV M (extLV M ρ zs) xs) (.conj (renG (rF a b k) φF) (renG (rM b k) φM)) ↔
      force J M c (extLV M (extLV M ρ xs) (witL M ρ a)) φF ∧ force J M c (extLV M (extLV M ρ xs) zs) φM := by
  have eF : ∀ i, i < a + b → (M.P.obj c).eqv (extLV M (extLV M ρ zs) xs (rF a b k i))
      (extLV M (extLV M ρ xs) (witL M ρ a) i) := fun i hi => by
    rw [val_rF M ρ zs xs a b k hk hb i hi]; exact (M.P.obj c).refl _
  have eM : ∀ i, i < k + b → (M.P.obj c).eqv (extLV M (extLV M ρ zs) xs (rM b k i))
      (extLV M (extLV M ρ xs) zs i) := fun i hi => by
    rw [val_rM M ρ zs xs b k hk hb i hi]; exact (M.P.obj c).refl _
  constructor
  · intro ⟨h1, h2⟩
    exact ⟨force_agree J M φF (a + b) hF eF ((force_ren J M φF _ _).1 h1),
      force_agree J M φM (k + b) hM eM ((force_ren J M φM _ _).1 h2)⟩
  · intro ⟨h1, h2⟩
    exact ⟨(force_ren J M φF _ _).2 (force_agree J M φF (a + b) hF (fun i hi => (M.P.obj c).symm (eF i hi)) h1),
      (force_ren J M φM _ _).2 (force_agree J M φM (k + b) hM (fun i hi => (M.P.obj c).symm (eM i hi)) h2)⟩

theorem fv_rF (a b k : Nat) : ∀ i, i < a + b → rF a b k i < (k + a) + b := fun i hi => by
  unfold rF
  match Nat.decLt i a with
  | isTrue h =>
    show i + k + b < k + a + b
    rw [Nat.add_comm i k]
    exact Nat.add_lt_add_right (Nat.add_lt_add_left h k) b
  | isFalse h => match not_lt_split h with
    | ⟨j, e⟩ =>
      subst e
      have hj : j < b := Nat.lt_of_add_lt_add_right (by rw [Nat.add_comm a b] at hi; exact hi)
      show subN (j + a) a < k + a + b
      rw [subN_add]
      exact Nat.lt_of_lt_of_le hj (Nat.le_add_left b _)

theorem fv_rM (a b k : Nat) : ∀ i, i < k + b → rM b k i < (k + a) + b := fun i hi => by
  unfold rM
  match Nat.decLt i k with
  | isTrue h =>
    show i + b < k + a + b
    exact Nat.add_lt_add_right (Nat.lt_of_lt_of_le h (Nat.le_add_right k a)) b
  | isFalse h => match not_lt_split h with
    | ⟨j, e⟩ =>
      subst e
      have hj : j < b := Nat.lt_of_add_lt_add_right (by rw [Nat.add_comm k b] at hi; exact hi)
      show subN (j + k) k < k + a + b
      rw [subN_add]
      exact Nat.lt_of_lt_of_le hj (Nat.le_add_left b _)

theorem fv_glF (A X : SObj) (B : Nat → SObj) (fu mx : Nat → GFm) (hF : ∀ n, FVg (A.n + (B n).n) (fu n))
    (hM : ∀ n, FVg (X.n + (B n).n) (mx n)) : FVg (X.n + A.n) (glF A X B fu mx) :=
  ⟨fv_ren A.φ (fun i hi => by rw [Nat.add_comm X.n A.n]; exact Nat.add_lt_add_right hi X.n) A.fv,
   fun n => fv_exN (B n).n ⟨fv_ren (fu n) (fv_rF A.n (B n).n X.n) (hF n),
     fv_ren (mx n) (fv_rM A.n (B n).n X.n) (hM n)⟩⟩

end Gt

end Found

#print axioms Found.Gt.disj_iff
#print axioms Found.Gt.fv_glF
#print axioms Found.Gt.fv_rF
#print axioms Found.Gt.fv_rM
