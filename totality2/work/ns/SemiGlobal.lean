/-
  ns/SemiGlobal.lean — T37 cycle 797 (goal G509): a global bound for the semi-implicit scheme over any ordered ring
  without zero divisors (ℚ included). If every step satisfies
    a_{t+1}(n) − a_t(n) = −x_n (a_{t+1}(n) + a_t(n)) + h N_t(n),  x_n ≥ 0,  Σ a_t N_t = 0,
    Σ_n (x_n + 2) N_t(n)² ≤ C·E_t²                     (nonlinearity controlled by the energy),
  and 4T·h²C·E_0 ≤ 1, then E_t ≤ 2E_0 for every t ≤ T. (For fixed truncation N the dyadic N satisfies the
  nonlinearity hypothesis with C = C_N by DyNBound and mode ≤ energy.)

  Lean 4 core plus ns/SemiBound (semi_bound), ns/RiccatiH (ric_horizon), ns/YoungM (pos_cancel), lib/RingTac.
    halve        2x ≤ 2y + w, w ≥ 0 ⇒ x ≤ y + w
    semi_global  the statement
-/
import ns.SemiBound
import ns.RiccatiH
import ns.YoungM

namespace SemiGlobal
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge SemiBound RiccatiH YoungM GoodModesQ RatModel

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)
include O

theorem halve (h10 : K.one ≠ K.zero) (x y w : R) (hw : O.nn w)
    (h : Le K O.toCone (K.add x x) (K.add (K.add y y) w)) : Le K O.toCone x (K.add y w) := by
  cases h with
  | intro d hd =>
    -- 2(y + w − x) = d + w ≥ 0
    have e : K.mul (K.add K.one K.one) (K.add (K.add y w) (K.neg x)) = K.add d w := by
      have t : K.mul (K.add K.one K.one) (K.add (K.add y w) (K.neg x))
          = K.add (K.add d w) (K.add (K.add (K.add y y) w) (K.neg (K.add (K.add x x) d))) := by lib_ring
      exact t.trans (by rw [hd.2]; lib_ring)
    have hnn := pos_cancel K O (K.add K.one K.one) _ (O.nn_add _ _ (nn_one' K O.toCone) (nn_one' K O.toCone))
      (ne_of_one_add K O h10 K.one (nn_one' K O.toCone)) (by rw [e]; exact O.nn_add _ _ hd.1 hw)
    exact ⟨_, hnn, by lib_ring⟩

theorem semi_global (h10 : K.one ≠ K.zero) (a : Nat → Nat → R) (x : Nat → R) (Nn : Nat → Nat → R)
    (h C : R) (N T : Nat) (hx : ∀ n, O.nn (x n)) (hC : O.nn C)
    (st : ∀ t n, K.add (a (t + 1) n) (K.neg (a t n)) = K.add (K.neg (K.mul (x n) (K.add (a (t + 1) n) (a t n))))
      (K.mul h (Nn t n)))
    (neutral : ∀ t, sumN K (fun n => K.mul (a t n) (Nn t n)) N = K.zero)
    (nb : ∀ t, Le K O.toCone (sumN K (fun n => K.mul (K.add (x n) (K.add K.one K.one)) (K.mul (Nn t n) (Nn t n))) N)
      (K.mul C (K.mul (sumN K (fun n => K.mul (a t n) (a t n)) N) (sumN K (fun n => K.mul (a t n) (a t n)) N))))
    (small : Le K O.toCone (K.mul (castN K (4 * T)) (K.mul (K.mul (K.mul h h) C) (sumN K (fun n => K.mul (a 0 n) (a 0 n)) N)))
      K.one) :
    ∀ t, t ≤ T → Le K O.toCone (sumN K (fun n => K.mul (a t n) (a t n)) N)
      (K.add (sumN K (fun n => K.mul (a 0 n) (a 0 n)) N) (sumN K (fun n => K.mul (a 0 n) (a 0 n)) N)) := by
  let E : Nat → R := fun t => sumN K (fun n => K.mul (a t n) (a t n)) N
  have hE : ∀ t, O.nn (E t) := fun t => sq_sum_nonneg K O.toCone (a t) N
  have hrec : ∀ t, Le K O.toCone (E (t + 1)) (K.add (E t) (K.mul (K.mul (K.mul h h) C) (K.mul (E t) (E t)))) := by
    intro t
    have sb := semi_bound K O.toCone (a t) (a (t + 1)) x (Nn t) h N hx (st t) (neutral t)
    -- drop the dissipation and bound the nonlinearity
    have d0 : Le K O.toCone (K.add (E (t + 1)) (E (t + 1)))
        (K.add (two K (sumN K (fun n => K.mul (a (t + 1) n) (a (t + 1) n)) N))
          (sumN K (fun n => K.mul (x n) (K.mul (K.add (a (t + 1) n) (a t n)) (K.add (a (t + 1) n) (a t n)))) N)) :=
      ⟨_, sumN_nn K O.toCone _ (fun n => O.nn_mul _ _ (hx n) (O.nn_sq _)) N, rfl⟩
    have d1 := le_trans' K O.toCone _ _ _ d0 sb
    have d2 := le_mul_nn K O.toCone (K.mul h h) _ _ (O.nn_sq h) (nb t)
    have d3 := le_trans' K O.toCone _ _ _ d1 (le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone _) d2)
    have w0 : O.nn (K.mul (K.mul (K.mul h h) C) (K.mul (E t) (E t))) :=
      O.nn_mul _ _ (O.nn_mul _ _ (O.nn_sq h) hC) (O.nn_sq _)
    apply halve K O h10 _ _ _ w0
    have e : K.add (two K (E t)) (K.mul (K.mul h h) (K.mul C (K.mul (E t) (E t))))
        = K.add (K.add (E t) (E t)) (K.mul (K.mul (K.mul h h) C) (K.mul (E t) (E t))) := by unfold two; lib_ring
    have d4 : Le K O.toCone (K.add (E (t + 1)) (E (t + 1)))
        (K.add (K.add (E t) (E t)) (K.mul (K.mul (K.mul h h) C) (K.mul (E t) (E t)))) := by
      rw [← e]; exact d3
    exact d4
  exact ric_horizon K O E (K.mul (K.mul h h) C) T (O.nn_mul _ _ (O.nn_sq h) hC) hE hrec small

end Gen

end SemiGlobal

#print axioms SemiGlobal.halve
#print axioms SemiGlobal.semi_global
