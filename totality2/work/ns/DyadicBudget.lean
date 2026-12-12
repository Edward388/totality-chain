/-
  ns/DyadicBudget.lean — T37 cycle 743 (goal G456): the dissipation budget for the dyadic model over any ring, and
  for the concrete supercritical model over any ordered ring / ℚ: the discrete L²_t H¹_x bound of the midpoints.

  Lean 4 core plus ns/DissBudget (budget, budget_le), ns/RatModel (P4, P2), ns/DyadicLargeData (E0),
  NSChain (dyadic_energy_neutral).
    dy_budget     E(T) + Σ_{t<T} h ν Σ_{n<N} k_{n+1} (a_{t+1}(n+1) + a_t(n+1))² = E(0)       (exact, any ring)
    model_budget  Σ_{t<T} h·3·Σ_{n<N} 4^{n+1} (a_{t+1}(n+1) + a_t(n+1))² ≤ E₀           (any ordered ring, ℚ)
-/
import ns.DissBudget
import ns.RatModel

namespace DyadicBudget
open DetChain NSChain LibRing DyadicLargeData DissBudget RatModel

section Gen
variable {R : Type} (K : CRing R)

theorem dy_budget (c k : Nat → R) (a : Nat → Nat → R) (h nu : R) (N : Nat)
    (h0 : ∀ t, a t 0 = K.zero) (hz : ∀ t n, N + 1 ≤ n → a t n = K.zero)
    (step : ∀ t n, K.add (a (t + 1) (n + 1)) (K.neg (a t (n + 1)))
      = K.mul h (K.add (K.neg (K.mul nu (K.mul (k (n + 1)) (K.add (a (t + 1) (n + 1)) (a t (n + 1))))))
          (dyN K c (fun i => K.add (a (t + 1) i) (a t i)) n))) (T : Nat) :
    K.add (En K (fun t n => a t (n + 1)) N T) (sumN K (D K (fun t n => a t (n + 1)) (fun n => k (n + 1)) h nu N) T)
      = E0 K a N :=
  budget K (fun t n => a t (n + 1)) (fun n => k (n + 1))
    (fun t n => dyN K c (fun i => K.add (a (t + 1) i) (a t i)) n) h nu N step
    (fun t => dyadic_energy_neutral K c (fun i => K.add (a (t + 1) i) (a t i)) N
      (by show K.add (a (t + 1) 0) (a t 0) = K.zero; rw [h0, h0, K.zero_add])
      (by show K.add (a (t + 1) (N + 1)) (a t (N + 1)) = K.zero
          rw [hz (t + 1) (N + 1) (Nat.le_refl _), hz t (N + 1) (Nat.le_refl _), K.zero_add])) T

theorem model_budget (P : Cone K) (a : Nat → Nat → R) (h : R) (N : Nat)
    (h0 : ∀ t, a t 0 = K.zero) (hz : ∀ t n, N + 1 ≤ n → a t n = K.zero)
    (step : ∀ t n, K.add (a (t + 1) (n + 1)) (K.neg (a t (n + 1)))
      = K.mul h (K.add (K.neg (K.mul (castN K 3) (K.mul (P4 K (n + 1)) (K.add (a (t + 1) (n + 1)) (a t (n + 1))))))
          (dyN K (P2 K) (fun i => K.add (a (t + 1) i) (a t i)) n))) (T : Nat) :
    Le K P (sumN K (D K (fun t n => a t (n + 1)) (fun n => P4 K (n + 1)) h (castN K 3) N) T) (E0 K a N) :=
  ⟨_, sq_sum_nonneg K P (fun n => a T (n + 1)) N, by
    rw [K.add_comm]; exact dy_budget K (P2 K) (P4 K) a h (castN K 3) N h0 hz step T⟩

end Gen

end DyadicBudget

#print axioms DyadicBudget.dy_budget
#print axioms DyadicBudget.model_budget
