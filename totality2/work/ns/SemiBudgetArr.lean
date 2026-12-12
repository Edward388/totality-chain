/-
  ns/SemiBudgetArr.lean — T37 cycle 868 (goal G577): the dissipation budget of the semi-implicit scheme for any
  energy-neutral nonlinearity bounded by C·E² (arrays a_t(n), n < N; every Galerkin truncation), over any ordered
  ring without zero divisors (ℚ included): if 4T·h²·C·E_0 ≤ 1 then
    Σ_{t<T} Σ_{n<N} x_n (a_{t+1}(n) + a_t(n))² ≤ 3E_0
  — the discrete ν∫‖∇u‖² dt ≤ (3/2)‖u_0‖² for the scheme with an explicit next state (SemiGeneral).

  Lean 4 core plus ns/SemiGlobal (semi_global, halve), ns/SemiBound (semi_bound), ns/SemiBudget (budget3).
-/
import ns.SemiGlobal
import ns.SemiBudget

namespace SemiBudgetArr
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge SemiBound SemiGlobal SemiBudget

theorem semi_budget {R : Type} (K : CRing R) (O : OrdR K) (h10 : K.one ≠ K.zero)
    (a : Nat → Nat → R) (x : Nat → R) (Nn : Nat → Nat → R) (h C : R) (N T : Nat) (hx : ∀ n, O.nn (x n)) (hC : O.nn C)
    (st : ∀ t n, K.add (a (t + 1) n) (K.neg (a t n)) = K.add (K.neg (K.mul (x n) (K.add (a (t + 1) n) (a t n))))
      (K.mul h (Nn t n)))
    (neutral : ∀ t, sumN K (fun n => K.mul (a t n) (Nn t n)) N = K.zero)
    (nb : ∀ t, Le K O.toCone (sumN K (fun n => K.mul (K.add (x n) (K.add K.one K.one)) (K.mul (Nn t n) (Nn t n))) N)
      (K.mul C (K.mul (sumN K (fun n => K.mul (a t n) (a t n)) N) (sumN K (fun n => K.mul (a t n) (a t n)) N))))
    (small : Le K O.toCone (K.mul (castN K (4 * T)) (K.mul (K.mul (K.mul h h) C) (sumN K (fun n => K.mul (a 0 n) (a 0 n)) N)))
      K.one) :
    Le K O.toCone (sumN K (fun t => sumN K (fun n => K.mul (x n) (K.mul (K.add (a (t + 1) n) (a t n)) (K.add (a (t + 1) n) (a t n)))) N) T)
      (K.add (K.add (sumN K (fun n => K.mul (a 0 n) (a 0 n)) N) (sumN K (fun n => K.mul (a 0 n) (a 0 n)) N))
        (sumN K (fun n => K.mul (a 0 n) (a 0 n)) N)) := by
  have hE : ∀ t, O.nn (sumN K (fun n => K.mul (a t n) (a t n)) N) := fun t => sq_sum_nonneg K O.toCone (a t) N
  have step : ∀ t, Le K O.toCone (K.add (K.add (sumN K (fun n => K.mul (a (t + 1) n) (a (t + 1) n)) N)
        (sumN K (fun n => K.mul (a (t + 1) n) (a (t + 1) n)) N))
      (sumN K (fun n => K.mul (x n) (K.mul (K.add (a (t + 1) n) (a t n)) (K.add (a (t + 1) n) (a t n)))) N))
      (K.add (K.add (sumN K (fun n => K.mul (a t n) (a t n)) N) (sumN K (fun n => K.mul (a t n) (a t n)) N))
        (K.mul (K.mul (K.mul h h) C) (K.mul (sumN K (fun n => K.mul (a t n) (a t n)) N) (sumN K (fun n => K.mul (a t n) (a t n)) N)))) := by
    intro t
    have sb := semi_bound K O.toCone (a t) (a (t + 1)) x (Nn t) h N hx (st t) (neutral t)
    have d2 := le_mul_nn K O.toCone (K.mul h h) _ _ (O.nn_sq h) (nb t)
    have d3 := le_trans' K O.toCone _ _ _ sb (le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone _) d2)
    cases d3 with
    | intro d hd => exact ⟨d, hd.1, by unfold SemiBound.two at hd; exact hd.2.trans (by lib_ring)⟩
  exact budget3 K O (fun t => sumN K (fun n => K.mul (a t n) (a t n)) N) _ (K.mul (K.mul h h) C) T (O.nn_mul _ _ (O.nn_sq h) hC) hE step
    (fun t ht => semi_global K O h10 a x Nn h C N T hx hC st neutral nb small t (Nat.le_of_lt ht)) small

end SemiBudgetArr

#print axioms SemiBudgetArr.semi_budget
