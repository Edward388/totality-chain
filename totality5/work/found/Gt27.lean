/-
  T194 (classifying topos), part 27. found/Gt27 — the gluing formula for
  representable sheaves on the syntactic site: for a covering family
  F_n : B_n → A and arrows m_n : B_n → X, the formula
  A.φ(ȳ) ∧ ⋁_n ∃x̄ (F_n(x̄, ȳ) ∧ m_n(x̄, z̄)); the renamings into its context
  and their valuation lemmas.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt26

namespace Found

namespace Gt

open Sh

/-- F_n (targets ȳ of size a, sources x̄ of size b) into the context x̄, z̄ (size k), ȳ -/
def rF (a b k : Nat) (i : Nat) : Nat :=
  match Nat.decLt i a with
  | isTrue _ => i + k + b
  | isFalse _ => subN i a

/-- m_n (targets z̄ of size k, sources x̄ of size b) into the same context -/
def rM (b k : Nat) (i : Nat) : Nat :=
  match Nat.decLt i k with
  | isTrue _ => i + b
  | isFalse _ => subN i k

def glF (A X : SObj) (B : Nat → SObj) (fu mx : Nat → GFm) : GFm :=
  .conj (renG (· + X.n) A.φ) (.sup (fun n => exN (B n).n
    (.conj (renG (rF A.n (B n).n X.n) (fu n)) (renG (rM (B n).n X.n) (mx n)))))

variable {C : ECat.{0, 0}} (M : @GStr C)

theorem val_rF {c : C.Ob} (ρ : Nat → (M.P.obj c).car) (zs xs : List (M.P.obj c).car) (a b k : Nat)
    (hk : lenG zs = k) (hb : lenG xs = b) :
    ∀ i, i < a + b → extLV M (extLV M ρ zs) xs (rF a b k i) = extLV M (extLV M ρ xs) (witL M ρ a) i := fun i hi => by
  have hw := len_witL M ρ a
  unfold rF
  match Nat.decLt i a with
  | isTrue h =>
    show extLV M (extLV M ρ zs) xs (i + k + b) = extLV M (extLV M ρ xs) (witL M ρ a) i
    rw [shift_val M _ xs b hb, shift_val M ρ zs k hk, witL_val M ρ a _ i h]
  | isFalse h => match not_lt_split h with
    | ⟨j, e⟩ =>
      subst e
      have hj : j < b := Nat.lt_of_add_lt_add_right (by rw [Nat.add_comm a b] at hi; exact hi)
      show extLV M (extLV M ρ zs) xs (subN (j + a) a) = extLV M (extLV M ρ xs) (witL M ρ a) (j + a)
      rw [subN_add, shift_val M _ _ a hw j]
      exact extLV_lt M _ _ xs j (by rw [hb]; exact hj)

theorem val_rM {c : C.Ob} (ρ : Nat → (M.P.obj c).car) (zs xs : List (M.P.obj c).car) (b k : Nat)
    (hk : lenG zs = k) (hb : lenG xs = b) :
    ∀ i, i < k + b → extLV M (extLV M ρ zs) xs (rM b k i) = extLV M (extLV M ρ xs) zs i := fun i hi => by
  unfold rM
  match Nat.decLt i k with
  | isTrue h =>
    show extLV M (extLV M ρ zs) xs (i + b) = extLV M (extLV M ρ xs) zs i
    rw [shift_val M _ xs b hb]
    exact extLV_lt M _ _ zs i (by rw [hk]; exact h)
  | isFalse h => match not_lt_split h with
    | ⟨j, e⟩ =>
      subst e
      have hj : j < b := Nat.lt_of_add_lt_add_right (by rw [Nat.add_comm k b] at hi; exact hi)
      show extLV M (extLV M ρ zs) xs (subN (j + k) k) = extLV M (extLV M ρ xs) zs (j + k)
      rw [subN_add, shift_val M _ zs k hk j]
      exact extLV_lt M _ _ xs j (by rw [hb]; exact hj)

end Gt

end Found

#print axioms Found.Gt.val_rF
#print axioms Found.Gt.val_rM
