/-
  lib/acc/AccNWAvg.lean — T46 shared library, P vs NP cell 4 (A3-EW), PRG counting side: the averaging step that
  fixes the advice of the Nisan–Wigderson reconstruction. If a sum over a list exceeds |list|·B, some element exceeds
  B (found by a finite search over the list, no choice); with a double sum the outer index and then the inner index
  are fixed the same way. In the reconstruction the outer index is the fixed part of the seed and the uniform tail,
  the inner one the predictor guess, and B is half the number of inputs.
    sumS_len, avg_ex            Σ_{a∈l} g a > |l|·B ⇒ ∃ a ∈ l, g a > B
    avg_ex2                     Σ_{a∈l} Σ_{b∈l'} g a b > |l|·(|l'|·B) ⇒ ∃ a ∈ l, b ∈ l', g a b > B
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccNWSeed

namespace LibAccNWAvg
open LibAccSmallBias

/-- **Averaging: a sum above |l|·B has a term above B.** -/
theorem avg_ex {A : Type} (g : A → Nat) (B : Nat) : ∀ l : List A, l.length * B < sumS g l → ∃ a, a ∈ l ∧ B < g a
  | [], h => absurd h (Nat.not_lt_zero _)
  | a :: l, h => by
    cases hc : Nat.decLt B (g a) with
    | isTrue hb => exact ⟨a, List.Mem.head _, hb⟩
    | isFalse hn =>
      have h1 : g a ≤ B := Nat.ge_of_not_lt hn
      have h2 : l.length * B < sumS g l := by
        have h' : (l.length + 1) * B < g a + sumS g l := h
        rw [Nat.succ_mul] at h'
        generalize l.length * B = X at h' ⊢
        generalize sumS g l = Y at h' ⊢
        generalize g a = Z at h' h1
        exact Nat.lt_of_add_lt_add_right (Nat.lt_of_lt_of_le h' (Nat.le_trans (Nat.le_of_eq (Nat.add_comm Z Y)) (Nat.add_le_add_left h1 Y)))
      match avg_ex g B l h2 with
      | ⟨b, hb, hg⟩ => exact ⟨b, List.Mem.tail _ hb, hg⟩

/-- **Averaging twice.** -/
theorem avg_ex2 {A C : Type} (g : A → C → Nat) (B : Nat) (l : List A) (l' : List C)
    (h : l.length * (l'.length * B) < sumS (fun a => sumS (fun b => g a b) l') l) :
    ∃ a b, a ∈ l ∧ b ∈ l' ∧ B < g a b :=
  match avg_ex (fun a => sumS (fun b => g a b) l') (l'.length * B) l h with
  | ⟨a, ha, hs⟩ =>
    match avg_ex (fun b => g a b) B l' hs with
    | ⟨b, hb, hg⟩ => ⟨a, b, ha, hb, hg⟩

end LibAccNWAvg

#print axioms LibAccNWAvg.avg_ex
#print axioms LibAccNWAvg.avg_ex2
