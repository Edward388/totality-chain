/-
  ns/CutChoose.lean — T37 (goal G859c2b2, piece b): choosing the Agmon cut, over an ordered field. For Z, B and a
  largest admissible index Mm with B ≤ 9(Mm+2)⁴Z, there is a cut Kc ≤ Mm with
    B ≤ 9(Kc+2)⁴Z     and     (Kc = 0  or  9(Kc+1)⁴Z ≤ B),
  i.e. (Kc+2)⁴ ≈ B/Z up to the factor (Kc+2)⁴ ≤ (2(Kc+1))⁴ (cut_ratio). Constructive: a scan over the indices using
  only the totality of the order (no decidability). This is the choice of K in the H² force bound
  ForceAgmonW.force_agmonW (Kc + 1 ≤ M with M = Mm + 1).

  Lean 4 core plus ns/LatticeStep, ns/EnstLocal.
-/
import ns.LatticeStep
import ns.EnstLocal

namespace CutChoose
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge LatticeStep

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

/-- the cut j is high enough: B ≤ 9(j+2)⁴Z -/
def Pc (Z B : R) (j : Nat) : Prop := Le K O.toCone B (K.mul (castN K 9) (K.mul (p4 K (castN K (j + 2))) Z))

/-- the cut j − 1 was too low: 9(j+1)⁴Z ≤ B -/
def Qc (Z B : R) (j : Nat) : Prop := Le K O.toCone (K.mul (castN K 9) (K.mul (p4 K (castN K (j + 1))) Z)) B

theorem cut_scan (Z B : R) : ∀ n : Nat, (∃ j, j ≤ n ∧ Pc K O Z B j ∧ (j = 0 ∨ Qc K O Z B j)) ∨ Qc K O Z B (n + 1)
  | 0 => by
    cases O.total B (K.mul (castN K 9) (K.mul (p4 K (castN K (0 + 2))) Z)) with
    | inl h => exact Or.inl ⟨0, Nat.le_refl 0, h, Or.inl rfl⟩
    | inr h => exact Or.inr h
  | n + 1 => by
    cases cut_scan Z B n with
    | inl h =>
      have ⟨j, hj, hp, hq⟩ := h
      exact Or.inl ⟨j, Nat.le_succ_of_le hj, hp, hq⟩
    | inr hq =>
      cases O.total B (K.mul (castN K 9) (K.mul (p4 K (castN K (n + 1 + 2))) Z)) with
      | inl h => exact Or.inl ⟨n + 1, Nat.le_refl _, h, Or.inr hq⟩
      | inr h => exact Or.inr h

/-- **The cut exists.** -/
theorem cut_choose (Z B : R) (Mm : Nat) (hBM : Pc K O Z B Mm) :
    ∃ Kc, Kc ≤ Mm ∧ Pc K O Z B Kc ∧ (Kc = 0 ∨ Qc K O Z B Kc) := by
  cases Mm with
  | zero => exact ⟨0, Nat.le_refl 0, hBM, Or.inl rfl⟩
  | succ m =>
    cases cut_scan K O Z B m with
    | inl h =>
      have ⟨j, hj, hp, hq⟩ := h
      exact ⟨j, Nat.le_succ_of_le hj, hp, hq⟩
    | inr hq => exact ⟨m + 1, Nat.le_refl _, hBM, Or.inr hq⟩

/-- (j+2)⁴ ≤ (2(j+1))⁴ -/
theorem cut_ratio (j : Nat) :
    Le K O.toCone (p4 K (castN K (j + 2))) (p4 K (K.add (castN K (j + 1)) (castN K (j + 1)))) := by
  have e : castN K (j + 2) = K.add (castN K (j + 1)) (castN K 1) := RatModel.cast_add K (j + 1) 1
  have h1 : Le K O.toCone (castN K 1) (castN K (j + 1)) :=
    RatModel.cast_mono K O.toCone 1 (j + 1) (Nat.succ_le_succ (Nat.zero_le j))
  have hx : Le K O.toCone (castN K (j + 2)) (K.add (castN K (j + 1)) (castN K (j + 1))) := by
    rw [e]; exact le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone _) h1
  have n1 : O.nn (castN K (j + 2)) := RatModel.nn_cast K O.toCone _
  have n2 : O.nn (K.add (castN K (j + 1)) (castN K (j + 1))) :=
    O.nn_add _ _ (RatModel.nn_cast K O.toCone _) (RatModel.nn_cast K O.toCone _)
  have s := EnstLocal.sq_mono K O _ _ n1 n2 hx
  exact EnstLocal.sq_mono K O _ _ (O.nn_sq _) (O.nn_sq _) s

end Gen

end CutChoose

#print axioms CutChoose.cut_scan
#print axioms CutChoose.cut_choose
#print axioms CutChoose.cut_ratio
