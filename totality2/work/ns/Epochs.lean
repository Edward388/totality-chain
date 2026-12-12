/-
  ns/Epochs.lean — T37 cycle 116: epochs of small dissipation (Leray's argument, discrete).

  Lean 4 core plus the shared lib/OField (totality), lib/Gronwall (le). For d_t ≥ 0, t < T:
    min_exists   ∃ i < T+1, ∀ j < T+1, d_i ≤ d_j                 (totality, no classical logic)
    epoch        Σ_{t<T+1} d_t ≤ S  ⇒  ∃ i < T+1, (T+1)·d_i ≤ S
  With LerayDiscrete (Σ_t hνD_t ≤ E_0): every run of every truncation has a step with
  hνD_t ≤ E_0/(T+1) — the discrete form of "regular times have full measure".
-/
import lib.OField
import NSChain

namespace Epochs
open DetChain LibRing LibCS LibGron LibOF

variable {R : Type} (K : CRing R) (P : Pos K)

def sumN' (d : Nat → R) : Nat → R
  | 0 => K.zero
  | n + 1 => K.add (sumN' d n) (d n)

theorem min_exists (F : OF K P) (d : Nat → R) : ∀ T, ∃ i, i < T + 1 ∧ ∀ j, j < T + 1 → le K P (d i) (d j)
  | 0 => ⟨0, Nat.zero_lt_succ 0, fun j hj => by
      have : j = 0 := Nat.le_zero.mp (Nat.le_of_lt_succ hj)
      rw [this]; exact le_refl K P _⟩
  | T + 1 => by
    have ⟨i, hi, hmin⟩ := min_exists F d T
    cases F.total (sub K (d (T + 1)) (d i)) with
    | inl h =>
      -- d_i ≤ d_{T+1}: keep i
      refine ⟨i, Nat.lt_succ_of_lt hi, fun j hj => ?_⟩
      cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with
      | inl e => rw [e]; exact h
      | inr l => exact hmin j l
    | inr h =>
      -- d_{T+1} ≤ d_i
      have h' : le K P (d (T + 1)) (d i) := by
        unfold le; rw [show sub K (d i) (d (T + 1)) = K.neg (sub K (d (T + 1)) (d i)) by lib_ring]; exact h
      refine ⟨T + 1, Nat.lt_succ_self _, fun j hj => ?_⟩
      cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with
      | inl e => rw [e]; exact le_refl K P _
      | inr l => exact le_trans K P h' (hmin j l)

theorem sum_ge (d : Nat → R) (m : R) : ∀ n, (∀ j, j < n → le K P m (d j)) →
    le K P (K.mul (castN K n) m) (sumN' K d n)
  | 0, _ => by unfold le; rw [show sub K (sumN' K d 0) (K.mul (castN K 0) m) = K.zero by
      show sub K K.zero (K.mul K.zero m) = K.zero; lib_ring]; exact P.nn_zero
  | n + 1, h => by
    have ih := sum_ge d m n (fun j hj => h j (Nat.lt_succ_of_lt hj))
    have hn := h n (Nat.lt_succ_self n)
    have := le_add2 K P ih hn
    rw [show K.add (K.mul (castN K n) m) m = K.mul (castN K (n + 1)) m by
      show _ = K.mul (K.add K.one (castN K n)) m; lib_ring] at this
    exact this

/-- **An epoch of small dissipation.** -/
theorem epoch (F : OF K P) (d : Nat → R) (S : R) (T : Nat) (hS : le K P (sumN' K d (T + 1)) S) :
    ∃ i, i < T + 1 ∧ le K P (K.mul (castN K (T + 1)) (d i)) S := by
  have ⟨i, hi, hmin⟩ := min_exists K P F d T
  exact ⟨i, hi, le_trans K P (sum_ge K P d (d i) (T + 1) hmin) hS⟩

end Epochs

#print axioms Epochs.min_exists
#print axioms Epochs.sum_ge
#print axioms Epochs.epoch
