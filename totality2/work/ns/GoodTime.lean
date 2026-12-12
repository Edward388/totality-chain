/-
  ns/GoodTime.lean — T37 cycle 746 (goal G459): good times. Among the first T+1 steps of the concrete model over
  any ordered ring (ℚ included) there is one whose dissipation is at most E₀/(T+1) — the discrete form of Leray's
  "u(t) ∈ H¹ for almost every t" (the set of bad times has small measure).

  Lean 4 core plus ns/DyadicBudget (model_budget), ns/RatModel (cast lemmas), lib/RingTac (lib_ring).
    avg_le      ∃ t ≤ T, (T+1)·d_t ≤ Σ_{j≤T} d_j      (total order, constructive by induction)
    good_time   ∃ t ≤ T, (T+1)·D_t ≤ E₀  for the concrete model
-/
import ns.DyadicBudget

namespace GoodTime
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLargeData DissBudget RatModel DyadicBudget DyadicLarge

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

theorem avg_le (d : Nat → R) (hd : ∀ t, O.nn (d t)) : ∀ T, ∃ t, t ≤ T ∧
    Le K O.toCone (K.mul (castN K (T + 1)) (d t)) (sumN K d (T + 1))
  | 0 => ⟨0, Nat.le_refl 0, ⟨K.zero, O.nn_zero, by
      show K.add (K.mul (K.add K.one K.zero) (d 0)) K.zero = K.add K.zero (d 0); lib_ring⟩⟩
  | T + 1 => by
    have ⟨t, ht, hle⟩ := avg_le d hd T
    have hc : O.nn (castN K (T + 1)) := nn_cast K O.toCone (T + 1)
    cases O.total (d t) (d (T + 1)) with
    | inl l =>
      refine ⟨t, Nat.le_succ_of_le ht, ?_⟩
      have := le_add' K O.toCone _ _ _ _ hle l
      have e : K.mul (castN K (T + 1 + 1)) (d t) = K.add (K.mul (castN K (T + 1)) (d t)) (d t) := by
        show K.mul (K.add K.one (castN K (T + 1))) (d t) = _; lib_ring
      rw [e]; exact this
    | inr l =>
      refine ⟨T + 1, Nat.le_refl _, ?_⟩
      have l2 := le_mul_nn K O.toCone _ _ _ hc l
      have := le_add' K O.toCone _ _ _ _ (le_trans' K O.toCone _ _ _ l2 hle) (le_refl' K O.toCone (d (T + 1)))
      have e : K.mul (castN K (T + 1 + 1)) (d (T + 1))
          = K.add (K.mul (castN K (T + 1)) (d (T + 1))) (d (T + 1)) := by
        show K.mul (K.add K.one (castN K (T + 1))) (d (T + 1)) = _; lib_ring
      rw [e]; exact this

theorem good_time (a : Nat → Nat → R) (h : R) (N : Nat) (hh : O.nn h)
    (h0 : ∀ t, a t 0 = K.zero) (hz : ∀ t n, N + 1 ≤ n → a t n = K.zero)
    (step : ∀ t n, K.add (a (t + 1) (n + 1)) (K.neg (a t (n + 1)))
      = K.mul h (K.add (K.neg (K.mul (castN K 3) (K.mul (P4 K (n + 1)) (K.add (a (t + 1) (n + 1)) (a t (n + 1))))))
          (dyN K (P2 K) (fun i => K.add (a (t + 1) i) (a t i)) n))) (T : Nat) :
    ∃ t, t ≤ T ∧ Le K O.toCone
      (K.mul (castN K (T + 1)) (D K (fun t n => a t (n + 1)) (fun n => P4 K (n + 1)) h (castN K 3) N t)) (E0 K a N) := by
  have hd : ∀ t, O.nn (D K (fun t n => a t (n + 1)) (fun n => P4 K (n + 1)) h (castN K 3) N t) := fun t =>
    O.nn_mul _ _ hh (O.nn_mul _ _ (nn_cast K O.toCone 3)
      (sumN_nn K O.toCone _ (fun n => O.nn_mul _ _ (nn_pw K O.toCone _ (nn_cast K O.toCone 4) (n + 1)) (O.nn_sq _)) N))
  have ⟨t, ht, hle⟩ := avg_le K O _ hd T
  exact ⟨t, ht, le_trans' K O.toCone _ _ _ hle (model_budget K O.toCone a h N h0 hz step (T + 1))⟩

end Gen

end GoodTime

#print axioms GoodTime.avg_le
#print axioms GoodTime.good_time
