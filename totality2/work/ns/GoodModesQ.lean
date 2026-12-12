/-
  ns/GoodModesQ.lean — T37 cycle 760 (goal G472): GoodModes in divided form over an ordered field (ℚ included):
  there is t ≤ T with, for every n < N,
    (a_{t+1}(n+1) + a_t(n+1))² ≤ E₀ · X_n⁻¹,   X_n = (T+1)·h·3·4^{n+1}    (h ≠ 0).

  Lean 4 core plus ns/GoodModes, ns/RatModelU (le_mul_rg), lib/RingTac (lib_ring).
    ne_of_one_add   1 ≠ 0, x ≥ 0 ⇒ 1 + x ≠ 0
    cast_succ_ne    castN (n+1) ≠ 0;  pw_ne  x ≠ 0 ⇒ xⁿ ≠ 0;  mul_ne  (no zero divisors)
    nn_inv'         x ≥ 0, x·x⁻¹ = 1 ⇒ x⁻¹ ≥ 0
    div_le          X ≥ 0, X·X⁻¹ = 1, X·y ≤ E ⇒ y ≤ E·X⁻¹
    good_modes_q    the statement
-/
import ns.GoodModes
import ns.RatModelU

namespace GoodModesQ
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLargeData DissBudget RatModel DyadicBudget DyadicLarge
  GoodTime DyadicModelMode GoodModes RatModelU

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)
include O

theorem one_eq_zero_of (h10 : K.one ≠ K.zero) (x : R) (hx : O.nn x) (e : K.add K.one x = K.zero) : False :=
  h10 (O.antisym _ _ ⟨x, hx, e⟩ ⟨K.one, nn_one' K O.toCone, K.zero_add _⟩)

theorem ne_of_one_add (h10 : K.one ≠ K.zero) (x : R) (hx : O.nn x) : K.add K.one x ≠ K.zero :=
  fun e => one_eq_zero_of K O h10 x hx e

theorem cast_succ_ne (h10 : K.one ≠ K.zero) (n : Nat) : castN K (n + 1) ≠ K.zero :=
  ne_of_one_add K O h10 _ (nn_cast K O.toCone n)

theorem mul_ne (x y : R) (hx : x ≠ K.zero) (hy : y ≠ K.zero) : K.mul x y ≠ K.zero := fun e => by
  cases O.noZD x y e with
  | inl h => exact hx h
  | inr h => exact hy h

theorem pw_ne (h10 : K.one ≠ K.zero) (x : R) (hx : x ≠ K.zero) : ∀ n, pw K x n ≠ K.zero
  | 0 => h10
  | n + 1 => mul_ne K O _ _ (pw_ne h10 x hx n) hx

theorem nn_inv' (h10 : K.one ≠ K.zero) (x xi : R) (hx : O.nn x) (hm : K.mul x xi = K.one) : O.nn xi := by
  cases O.total K.zero xi with
  | inl l => cases l with
    | intro d hd => rw [← hd.2, K.zero_add]; exact hd.1
  | inr l => cases l with
    | intro d hd =>
      exfalso
      have e : K.add K.one (K.mul x d) = K.zero := by
        have : d = K.neg xi := by
          have : d = K.add (K.add xi d) (K.neg xi) := by lib_ring
          rw [this, hd.2]; lib_ring
        rw [this, ← hm]; lib_ring
      exact one_eq_zero_of K O h10 _ (O.nn_mul _ _ hx hd.1) e

theorem div_le (X Xi y E : R) (h10 : K.one ≠ K.zero) (hX : O.nn X) (hm : K.mul X Xi = K.one)
    (h : Le K O.toCone (K.mul X y) E) : Le K O.toCone y (K.mul E Xi) := by
  have l := le_mul_rg K O.toCone Xi _ _ (nn_inv' K O h10 X Xi hX hm) h
  have e : K.mul (K.mul X y) Xi = y := by
    have : K.mul (K.mul X y) Xi = K.mul (K.mul X Xi) y := by lib_ring
    rw [this, hm]; lib_ring
  rw [e] at l; exact l

end Gen

theorem good_modes_q {R : Type} (K : CRing R) (O : OrdR K) (inv : R → R)
    (mul_inv : ∀ x, x ≠ K.zero → K.mul x (inv x) = K.one) (h10 : K.one ≠ K.zero)
    (a : Nat → Nat → R) (h : R) (N : Nat) (hh : O.nn h) (hh0 : h ≠ K.zero)
    (h0 : ∀ t, a t 0 = K.zero) (hz : ∀ t n, N + 1 ≤ n → a t n = K.zero)
    (step : ∀ t n, K.add (a (t + 1) (n + 1)) (K.neg (a t (n + 1)))
      = K.mul h (K.add (K.neg (K.mul (castN K 3) (K.mul (P4 K (n + 1)) (K.add (a (t + 1) (n + 1)) (a t (n + 1))))))
          (dyN K (P2 K) (fun i => K.add (a (t + 1) i) (a t i)) n))) (T : Nat) :
    ∃ t, t ≤ T ∧ ∀ n, n < N → Le K O.toCone
      (K.mul (K.add (a (t + 1) (n + 1)) (a t (n + 1))) (K.add (a (t + 1) (n + 1)) (a t (n + 1))))
      (K.mul (E0 K a N) (inv (K.mul (castN K (T + 1)) (K.mul h (K.mul (castN K 3) (P4 K (n + 1))))))) := by
  have ⟨t, ht, hb⟩ := good_modes K O a h N hh h0 hz step T
  refine ⟨t, ht, fun n hn => ?_⟩
  have hX0 : K.mul (castN K (T + 1)) (K.mul h (K.mul (castN K 3) (P4 K (n + 1)))) ≠ K.zero :=
    mul_ne K O _ _ (cast_succ_ne K O h10 T) (mul_ne K O _ _ hh0 (mul_ne K O _ _ (cast_succ_ne K O h10 2)
      (pw_ne K O h10 _ (cast_succ_ne K O h10 3) (n + 1))))
  have hXn : O.nn (K.mul (castN K (T + 1)) (K.mul h (K.mul (castN K 3) (P4 K (n + 1))))) :=
    O.nn_mul _ _ (nn_cast K O.toCone _) (O.nn_mul _ _ hh (O.nn_mul _ _ (nn_cast K O.toCone 3)
      (nn_pw K O.toCone _ (nn_cast K O.toCone 4) (n + 1))))
  apply div_le K O _ _ _ _ h10 hXn (mul_inv _ hX0)
  have e : K.mul (K.mul (castN K (T + 1)) (K.mul h (K.mul (castN K 3) (P4 K (n + 1)))))
      (K.mul (K.add (a (t + 1) (n + 1)) (a t (n + 1))) (K.add (a (t + 1) (n + 1)) (a t (n + 1))))
      = K.mul (castN K (T + 1)) (K.mul h (K.mul (castN K 3) (K.mul (P4 K (n + 1))
        (K.mul (K.add (a (t + 1) (n + 1)) (a t (n + 1))) (K.add (a (t + 1) (n + 1)) (a t (n + 1))))))) := by lib_ring
  rw [e]; exact hb n hn

end GoodModesQ

#print axioms GoodModesQ.one_eq_zero_of
#print axioms GoodModesQ.ne_of_one_add
#print axioms GoodModesQ.cast_succ_ne
#print axioms GoodModesQ.mul_ne
#print axioms GoodModesQ.pw_ne
#print axioms GoodModesQ.nn_inv'
#print axioms GoodModesQ.div_le
#print axioms GoodModesQ.good_modes_q
