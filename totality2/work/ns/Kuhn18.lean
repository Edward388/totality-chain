/-
  ns/Kuhn18.lean — T37 goal NS-CN1c-3 (Sperner labellings and their top faces): a labelling ℓ of the points of
  {0, …, M}ⁿ (lists of length n) is a Sperner labelling when
    S1  ℓ v ≤ n,     S2  v_q = 0 ⇒ ℓ v ≠ q  (q < n),     S3  v_p = M ⇒ ℓ v ≤ p  (p < n).
  The face labelling ℓ'(v) = ℓ(v ++ [M]) of a Sperner labelling in dimension m + 1 is a Sperner labelling in
  dimension m (S1 for ℓ' is S3 for ℓ at p = m).
    at_snoc, at_snoc_len    entries of v ++ [c]
    Sperner, face_sperner
  Lean 4 core plus ns/Kuhn3. Proofs by hand.
-/
import ns.Kuhn3

namespace Kuhn18
open Kuhn3

theorem at_snoc (c : Nat) : ∀ (v : List Nat) (q : Nat), q < v.length → atN (v ++ [c]) q = atN v q
  | [], _, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: xs, q + 1, h => at_snoc c xs q (Nat.le_of_succ_le_succ h)

theorem at_snoc_len (c : Nat) : ∀ v : List Nat, atN (v ++ [c]) v.length = c
  | [] => rfl
  | _ :: xs => at_snoc_len c xs

theorem len_snoc' (c : Nat) : ∀ v : List Nat, (v ++ [c]).length = v.length + 1
  | [] => rfl
  | _ :: xs => congrArg Nat.succ (len_snoc' c xs)

/-- Sperner labelling of {0, …, M}ⁿ. -/
def Sperner (M n : Nat) (ℓ : List Nat → Nat) : Prop :=
  (∀ v, v.length = n → ℓ v ≤ n) ∧
  (∀ v q, v.length = n → q < n → atN v q = 0 → ℓ v ≠ q) ∧
  (∀ v p, v.length = n → p < n → atN v p = M → ℓ v ≤ p)

/-- **The top face of a Sperner labelling is a Sperner labelling.** -/
theorem face_sperner (M m : Nat) (ℓ : List Nat → Nat) (h : Sperner M (m + 1) ℓ) :
    Sperner M m (fun v => ℓ (v ++ [M])) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    have hl : (v ++ [M]).length = m + 1 := by rw [len_snoc', hv]
    have ht : atN (v ++ [M]) m = M := by
      rw [← hv]
      exact at_snoc_len M v
    exact h.2.2 (v ++ [M]) m hl (Nat.lt_succ_self m) ht
  · intro v q hv hq h0
    have hl : (v ++ [M]).length = m + 1 := by rw [len_snoc', hv]
    have hq' : q < v.length := by rw [hv]; exact hq
    have h0' : atN (v ++ [M]) q = 0 := by rw [at_snoc M v q hq']; exact h0
    exact h.2.1 (v ++ [M]) q hl (Nat.lt_succ_of_lt hq) h0'
  · intro v p hv hp hM
    have hl : (v ++ [M]).length = m + 1 := by rw [len_snoc', hv]
    have hp' : p < v.length := by rw [hv]; exact hp
    have hM' : atN (v ++ [M]) p = M := by rw [at_snoc M v p hp']; exact hM
    exact h.2.2 (v ++ [M]) p hl (Nat.lt_succ_of_lt hp) hM'

end Kuhn18

#print axioms Kuhn18.at_snoc
#print axioms Kuhn18.at_snoc_len
#print axioms Kuhn18.len_snoc'
#print axioms Kuhn18.Sperner
#print axioms Kuhn18.face_sperner
