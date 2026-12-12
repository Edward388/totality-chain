/-
  ns/SemiBound.lean — T37 cycle 792 (goal G503): the energy inequality of the semi-implicit scheme over any ring
  with a positive cone (ℚ included): with a'_n − a_n = −x_n s_n + h N_n (s = a' + a), x_n ≥ 0 and Σ a N = 0,
    2E' + Σ x_n s_n² ≤ 2E + h² Σ (x_n + 2) N_n².
  The growth per step is O(h²)·Σ(x+2)N²: second order, as for CN, but with an explicit next state (ForcedCN).

  Lean 4 core plus ns/SemiEnergy (semi_energy), ns/DyadicLarge (le_add', sum_le), lib/RingTac.
    mode_bound   2(a'² − a²) + x s² ≤ h²(x + 2)N² + 4h·a·N      (completing the square x(s + hN)² ≥ 0)
    semi_bound   the summed inequality
-/
import ns.SemiEnergy
import ns.DyadicLarge

namespace SemiBound
open DetChain NSChain LibRing DyadicLarge SemiEnergy

section Gen
variable {R : Type} (K : CRing R) (P : Cone K)

def two (y : R) : R := K.add y y

theorem mode_bound (a a' x hN0 h : R) (hx : P.nn x)
    (st : K.add a' (K.neg a) = K.add (K.neg (K.mul x (K.add a' a))) (K.mul h hN0)) :
    Le K P (K.add (two K (K.mul a' a')) (K.mul x (K.mul (K.add a' a) (K.add a' a))))
      (K.add (two K (K.mul a a)) (K.add (K.mul (K.mul h h) (K.mul (K.add x (K.add K.one K.one)) (K.mul hN0 hN0)))
        (two K (two K (K.mul h (K.mul a hN0)))))) := by
  -- witness: x (s + hN)²
  refine ⟨K.mul x (K.mul (K.add (K.add a' a) (K.mul h hN0)) (K.add (K.add a' a) (K.mul h hN0))),
    P.nn_mul _ _ hx (P.nn_sq _), ?_⟩
  -- use a' = a − x s + hN to eliminate a'² via the step
  have z : K.add (K.add a' (K.neg a)) (K.neg (K.add (K.neg (K.mul x (K.add a' a))) (K.mul h hN0))) = K.zero := by
    rw [st]; lib_ring
  have t : K.add (K.add (two K (K.mul a' a')) (K.mul x (K.mul (K.add a' a) (K.add a' a))))
        (K.mul x (K.mul (K.add (K.add a' a) (K.mul h hN0)) (K.add (K.add a' a) (K.mul h hN0))))
      = K.add (K.add (two K (K.mul a a)) (K.add (K.mul (K.mul h h) (K.mul (K.add x (K.add K.one K.one)) (K.mul hN0 hN0)))
          (two K (two K (K.mul h (K.mul a hN0))))))
        (K.mul (K.add (two K (K.add a' a)) (two K (K.mul h hN0)))
          (K.add (K.add a' (K.neg a)) (K.neg (K.add (K.neg (K.mul x (K.add a' a))) (K.mul h hN0))))) := by
    unfold two; lib_ring
  exact t.trans (by rw [z]; lib_ring)

theorem two_sum (f : Nat → R) : ∀ M, sumN K (fun n => two K (f n)) M = two K (sumN K f M)
  | 0 => by show K.zero = K.add K.zero K.zero; lib_ring
  | M + 1 => by
    show K.add (sumN K (fun n => two K (f n)) M) (two K (f M)) = two K (K.add (sumN K f M) (f M))
    rw [two_sum f M]; unfold two; lib_ring

theorem semi_bound (a a' x Nn : Nat → R) (h : R) (N : Nat) (hx : ∀ n, P.nn (x n))
    (st : ∀ n, K.add (a' n) (K.neg (a n)) = K.add (K.neg (K.mul (x n) (K.add (a' n) (a n)))) (K.mul h (Nn n)))
    (neutral : sumN K (fun n => K.mul (a n) (Nn n)) N = K.zero) :
    Le K P (K.add (two K (sumN K (fun n => K.mul (a' n) (a' n)) N))
        (sumN K (fun n => K.mul (x n) (K.mul (K.add (a' n) (a n)) (K.add (a' n) (a n)))) N))
      (K.add (two K (sumN K (fun n => K.mul (a n) (a n)) N))
        (K.mul (K.mul h h) (sumN K (fun n => K.mul (K.add (x n) (K.add K.one K.one)) (K.mul (Nn n) (Nn n))) N))) := by
  have sm := sum_le K P _ _ (fun n => mode_bound K P (a n) (a' n) (x n) (Nn n) h (hx n) (st n)) N
  let A' : Nat → R := fun n => K.mul (a' n) (a' n)
  let A : Nat → R := fun n => K.mul (a n) (a n)
  let D : Nat → R := fun n => K.mul (x n) (K.mul (K.add (a' n) (a n)) (K.add (a' n) (a n)))
  let G : Nat → R := fun n => K.mul (K.add (x n) (K.add K.one K.one)) (K.mul (Nn n) (Nn n))
  let C : Nat → R := fun n => K.mul (a n) (Nn n)
  have L : sumN K (fun n => K.add (two K (A' n)) (D n)) N = K.add (two K (sumN K A' N)) (sumN K D N) := by
    rw [sumN_add, two_sum]
  have Rr : sumN K (fun n => K.add (two K (A n)) (K.add (K.mul (K.mul h h) (G n)) (two K (two K (K.mul h (C n)))))) N
      = K.add (K.add (two K (sumN K A N)) (K.mul (K.mul h h) (sumN K G N))) (two K (two K (K.mul h (sumN K C N)))) := by
    rw [sumN_add, sumN_add, two_sum, sumN_mul_left, two_sum, two_sum, sumN_mul_left]; lib_ring
  have sm' : Le K P (sumN K (fun n => K.add (two K (A' n)) (D n)) N)
      (sumN K (fun n => K.add (two K (A n)) (K.add (K.mul (K.mul h h) (G n)) (two K (two K (K.mul h (C n)))))) N) := sm
  rw [L, Rr] at sm'
  have hC : sumN K C N = K.zero := neutral
  rw [hC] at sm'
  have e : K.add (K.add (two K (sumN K A N)) (K.mul (K.mul h h) (sumN K G N))) (two K (two K (K.mul h K.zero)))
      = K.add (two K (sumN K A N)) (K.mul (K.mul h h) (sumN K G N)) := by unfold two; lib_ring
  rw [e] at sm'; exact sm'

end Gen

end SemiBound

#print axioms SemiBound.mode_bound
#print axioms SemiBound.two_sum
#print axioms SemiBound.semi_bound
