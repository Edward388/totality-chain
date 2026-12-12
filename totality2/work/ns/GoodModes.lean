/-
  ns/GoodModes.lean — T37 cycle 750 (goal G463): at a good time every midpoint mode decays like 2^{-n}, with no
  large-data hypothesis: for the concrete model over any ordered ring (ℚ included) there is t ≤ T with
    (T+1)·h·3·4^{n+1}·(a_{t+1}(n+1) + a_t(n+1))² ≤ E₀   for every n < N.

  Lean 4 core plus ns/GoodTime (good_time), ns/DyadicModelMode (term_le), ns/RatModel.
    good_modes   the statement above
-/
import ns.GoodTime
import ns.DyadicModelMode

namespace GoodModes
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLargeData DissBudget RatModel DyadicBudget DyadicLarge
  GoodTime DyadicModelMode

theorem good_modes {R : Type} (K : CRing R) (O : OrdR K) (a : Nat → Nat → R) (h : R) (N : Nat) (hh : O.nn h)
    (h0 : ∀ t, a t 0 = K.zero) (hz : ∀ t n, N + 1 ≤ n → a t n = K.zero)
    (step : ∀ t n, K.add (a (t + 1) (n + 1)) (K.neg (a t (n + 1)))
      = K.mul h (K.add (K.neg (K.mul (castN K 3) (K.mul (P4 K (n + 1)) (K.add (a (t + 1) (n + 1)) (a t (n + 1))))))
          (dyN K (P2 K) (fun i => K.add (a (t + 1) i) (a t i)) n))) (T : Nat) :
    ∃ t, t ≤ T ∧ ∀ n, n < N → Le K O.toCone
      (K.mul (castN K (T + 1)) (K.mul h (K.mul (castN K 3) (K.mul (P4 K (n + 1))
        (K.mul (K.add (a (t + 1) (n + 1)) (a t (n + 1))) (K.add (a (t + 1) (n + 1)) (a t (n + 1))))))))
      (E0 K a N) := by
  have ⟨t, ht, hle⟩ := good_time K O a h N hh h0 hz step T
  refine ⟨t, ht, fun n hn => ?_⟩
  have tl := term_le K O.toCone (fun j => K.mul (P4 K (j + 1))
      (K.mul (K.add (a (t + 1) (j + 1)) (a t (j + 1))) (K.add (a (t + 1) (j + 1)) (a t (j + 1)))))
    (fun j => O.nn_mul _ _ (nn_pw K O.toCone _ (nn_cast K O.toCone 4) (j + 1)) (O.nn_sq _)) n N hn
  have l1 := le_mul_nn K O.toCone (castN K 3) _ _ (nn_cast K O.toCone 3) tl
  have l2 := le_mul_nn K O.toCone h _ _ hh l1
  have l3 := le_mul_nn K O.toCone (castN K (T + 1)) _ _ (nn_cast K O.toCone (T + 1)) l2
  exact le_trans' K O.toCone _ _ _ l3 hle

end GoodModes

#print axioms GoodModes.good_modes
