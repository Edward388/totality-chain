/-
  ns/GoodState.lean — T37 cycle 763 (goal G475): at a good time the new state itself is bounded mode by mode, over
  an ordered field (ℚ included), with no large-data hypothesis. With B(i) = E₀·X_{i−1}⁻¹ (i ≥ 1), B(0) = E₀,
  X_n = (T+1)·h·3·4^{n+1}: there is t ≤ T with, for every n < N,
    4·a_{t+1}(n+1)² ≤ 2B(n+1) + 4h²(9·16^{n+1}·B(n+1) + 2·4ⁿ·B(n)² + 2·4^{n+1}·B(n+1)B(n+2)).

  Lean 4 core plus ns/GoodModesQ, ns/DyNBound (dyN_sq), ns/MidRecover (recover, le_two_mul).
    Bf, s_le_B     every midpoint mode is ≤ B (interior: GoodModesQ; boundary and beyond the truncation: 0)
    good_state     the statement
-/
import ns.GoodModesQ
import ns.DyNBound

namespace GoodState
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLargeData RatModel DyadicLarge GoodModesQ MidRecover
  DyNBound RatModelU

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) (inv : R → R)

def X (h : R) (T n : Nat) : R := K.mul (castN K (T + 1)) (K.mul h (K.mul (castN K 3) (P4 K (n + 1))))

def Bf (E h : R) (T : Nat) : Nat → R
  | 0 => E
  | i + 1 => K.mul E (inv (X K h T i))

end Gen

theorem good_state {R : Type} (K : CRing R) (O : OrdR K) (inv : R → R)
    (mul_inv : ∀ x, x ≠ K.zero → K.mul x (inv x) = K.one) (h10 : K.one ≠ K.zero)
    (a : Nat → Nat → R) (h : R) (N : Nat) (hh : O.nn h) (hh0 : h ≠ K.zero)
    (h0 : ∀ t, a t 0 = K.zero) (hz : ∀ t n, N + 1 ≤ n → a t n = K.zero)
    (step : ∀ t n, K.add (a (t + 1) (n + 1)) (K.neg (a t (n + 1)))
      = K.mul h (K.add (K.neg (K.mul (castN K 3) (K.mul (P4 K (n + 1)) (K.add (a (t + 1) (n + 1)) (a t (n + 1))))))
          (dyN K (P2 K) (fun i => K.add (a (t + 1) i) (a t i)) n))) (T : Nat) :
    ∃ t, t ≤ T ∧ ∀ n, n < N → Le K O.toCone
      (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.mul (a (t + 1) (n + 1)) (a (t + 1) (n + 1))))
      (K.add (two K (Bf K inv (E0 K a N) h T (n + 1)))
        (two K (two K (K.mul (K.mul h h)
          (K.add (K.mul (K.mul (castN K 3) (castN K 3)) (K.mul (K.mul (P4 K (n + 1)) (P4 K (n + 1))) (Bf K inv (E0 K a N) h T (n + 1))))
            (K.add (two K (K.mul (K.mul (P2 K n) (P2 K n)) (K.mul (Bf K inv (E0 K a N) h T n) (Bf K inv (E0 K a N) h T n))))
              (two K (K.mul (K.mul (P2 K (n + 1)) (P2 K (n + 1)))
                (K.mul (Bf K inv (E0 K a N) h T (n + 1)) (Bf K inv (E0 K a N) h T (n + 2))))))))))) := by
  have ⟨t, ht, hb⟩ := good_modes_q K O inv mul_inv h10 a h N hh hh0 h0 hz step T
  refine ⟨t, ht, fun n hn => ?_⟩
  let s : Nat → R := fun i => K.add (a (t + 1) i) (a t i)
  have hE : O.nn (E0 K a N) := sq_sum_nonneg K O.toCone (fun n => a 0 (n + 1)) N
  have hXnn : ∀ i, O.nn (X K h T i) := fun i =>
    O.nn_mul _ _ (nn_cast K O.toCone _) (O.nn_mul _ _ hh (O.nn_mul _ _ (nn_cast K O.toCone 3)
      (nn_pw K O.toCone _ (nn_cast K O.toCone 4) (i + 1))))
  have hX0 : ∀ i, X K h T i ≠ K.zero := fun i =>
    mul_ne K O _ _ (cast_succ_ne K O h10 T) (mul_ne K O _ _ hh0 (mul_ne K O _ _ (cast_succ_ne K O h10 2)
      (pw_ne K O h10 _ (cast_succ_ne K O h10 3) (i + 1))))
  have hBnn : ∀ i, O.nn (Bf K inv (E0 K a N) h T i) := fun i => by
    cases i with
    | zero => exact hE
    | succ i => exact O.nn_mul _ _ hE (nn_inv' K O h10 _ _ (hXnn i) (mul_inv _ (hX0 i)))
  have zero_le : ∀ i, s i = K.zero → Le K O.toCone (K.mul (s i) (s i)) (Bf K inv (E0 K a N) h T i) := by
    intro i hi
    rw [hi, mul_zero K]; exact ⟨_, hBnn i, K.zero_add _⟩
  have sB : ∀ i, Le K O.toCone (K.mul (s i) (s i)) (Bf K inv (E0 K a N) h T i) := by
    intro i
    cases i with
    | zero => exact zero_le 0 (by show K.add (a (t + 1) 0) (a t 0) = K.zero; rw [h0, h0, K.zero_add])
    | succ i =>
      cases Nat.lt_or_ge i N with
      | inl l => exact hb i l
      | inr g => exact zero_le (i + 1) (by
          show K.add (a (t + 1) (i + 1)) (a t (i + 1)) = K.zero
          rw [hz (t + 1) (i + 1) (Nat.succ_le_succ g), hz t (i + 1) (Nat.succ_le_succ g), K.zero_add])
  have rc := recover K O.toCone (a t (n + 1)) (a (t + 1) (n + 1)) (P4 K (n + 1))
    (dyN K (P2 K) s n) h (castN K 3) (step t n)
  apply le_trans' K O.toCone _ _ _ rc
  have dn := dyN_sq K O.toCone (P2 K) s n _ _ _ (hBnn (n + 2)) (sB n) (sB (n + 1)) (sB (n + 2)) (hBnn n)
  have kk := le_two_mul K O.toCone (K.mul (castN K 3) (castN K 3)) _ _ (O.nn_sq _)
    (le_two_mul K O.toCone (K.mul (P4 K (n + 1)) (P4 K (n + 1))) _ _ (O.nn_sq _) (sB (n + 1)))
  have inner := le_add' K O.toCone _ _ _ _ kk dn
  have hh2 := le_two_mul K O.toCone (K.mul h h) _ _ (O.nn_sq h) inner
  have tw : ∀ x y, Le K O.toCone x y → Le K O.toCone (two K x) (two K y) := fun x y l => le_add' K O.toCone _ _ _ _ l l
  exact le_add' K O.toCone _ _ _ _ (tw _ _ (sB (n + 1))) (tw _ _ (tw _ _ hh2))

end GoodState

#print axioms GoodState.good_state
