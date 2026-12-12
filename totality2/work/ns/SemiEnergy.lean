/-
  ns/SemiEnergy.lean — T37 cycle 789 (goal G500): the exact energy identity of the semi-implicit scheme
  (dissipation implicit, nonlinearity explicit) over any commutative ring:
    a'_n − a_n = −x_n (a'_n + a_n) + h N_n,   Σ_{n<N} a_n N_n = 0  (neutrality at the old state)
  ⇒ E' + Σ x_n (a'_n + a_n)² = E + h Σ (a'_n − a_n) N_n.
  The defect h Σ (a' − a) N is O(h²) (a' − a = O(h)); with it bounded, the large-data argument carries over.

  Lean 4 core plus NSChain (sumN), lib/RingTac (lib_ring).
    step_energy   one mode:  a'² − a² + x(a'+a)² = h (a' − a) N + 2 h a N
    semi_energy   the summed identity
-/
import NSChain
import lib.RingTac

namespace SemiEnergy
open DetChain NSChain LibRing

section Gen
variable {R : Type} (K : CRing R)

theorem step_energy (a a' x hN : R) (st : K.add a' (K.neg a) = K.add (K.neg (K.mul x (K.add a' a))) hN) :
    K.add (K.mul a' a') (K.mul x (K.mul (K.add a' a) (K.add a' a)))
      = K.add (K.add (K.mul a a) (K.mul (K.add a' (K.neg a)) hN)) (K.add (K.mul a hN) (K.mul a hN)) := by
  -- (a' − a)(a' + a) = −x s² + hN·s, and hN·s = hN(a' − a) + 2 a hN
  have t : K.add (K.mul a' a') (K.mul x (K.mul (K.add a' a) (K.add a' a)))
      = K.add (K.add (K.mul a a) (K.mul (K.add a' (K.neg a)) (K.add a' a)))
        (K.mul x (K.mul (K.add a' a) (K.add a' a))) := by lib_ring
  have z : K.mul (K.add a' (K.neg a)) (K.add a' a)
      = K.add (K.neg (K.mul x (K.mul (K.add a' a) (K.add a' a)))) (K.mul hN (K.add a' a)) := by
    have u : K.mul (K.add a' (K.neg a)) (K.add a' a)
        = K.add (K.mul (K.add (K.neg (K.mul x (K.add a' a))) hN) (K.add a' a))
          (K.mul (K.add (K.add a' (K.neg a)) (K.neg (K.add (K.neg (K.mul x (K.add a' a))) hN))) (K.add a' a)) := by lib_ring
    exact u.trans (by rw [st]; lib_ring)
  rw [t, z]
  have w : K.mul hN (K.add a' a) = K.add (K.mul (K.add a' (K.neg a)) hN) (K.add (K.mul a hN) (K.mul a hN)) := by lib_ring
  rw [w]; lib_ring

theorem semi_energy (a a' x Nn : Nat → R) (h : R)
    (st : ∀ n, K.add (a' n) (K.neg (a n)) = K.add (K.neg (K.mul (x n) (K.add (a' n) (a n)))) (K.mul h (Nn n)))
    (N : Nat) (neutral : sumN K (fun n => K.mul (a n) (Nn n)) N = K.zero) :
    K.add (sumN K (fun n => K.mul (a' n) (a' n)) N) (sumN K (fun n => K.mul (x n) (K.mul (K.add (a' n) (a n)) (K.add (a' n) (a n)))) N)
      = K.add (sumN K (fun n => K.mul (a n) (a n)) N)
          (K.mul h (sumN K (fun n => K.mul (K.add (a' n) (K.neg (a n))) (Nn n)) N)) := by
  have gen : ∀ M, K.add (sumN K (fun n => K.mul (a' n) (a' n)) M)
      (sumN K (fun n => K.mul (x n) (K.mul (K.add (a' n) (a n)) (K.add (a' n) (a n)))) M)
      = K.add (K.add (sumN K (fun n => K.mul (a n) (a n)) M)
          (K.mul h (sumN K (fun n => K.mul (K.add (a' n) (K.neg (a n))) (Nn n)) M)))
        (K.mul (K.add h h) (sumN K (fun n => K.mul (a n) (Nn n)) M)) := by
    intro M
    induction M with
    | zero => show K.add K.zero K.zero = K.add (K.add K.zero (K.mul h K.zero)) (K.mul (K.add h h) K.zero); lib_ring
    | succ M ih =>
      have e := step_energy K (a M) (a' M) (x M) (K.mul h (Nn M)) (st M)
      show K.add (K.add (sumN K (fun n => K.mul (a' n) (a' n)) M) (K.mul (a' M) (a' M)))
          (K.add (sumN K (fun n => K.mul (x n) (K.mul (K.add (a' n) (a n)) (K.add (a' n) (a n)))) M)
            (K.mul (x M) (K.mul (K.add (a' M) (a M)) (K.add (a' M) (a M)))))
        = K.add (K.add (K.add (sumN K (fun n => K.mul (a n) (a n)) M) (K.mul (a M) (a M)))
            (K.mul h (K.add (sumN K (fun n => K.mul (K.add (a' n) (K.neg (a n))) (Nn n)) M)
              (K.mul (K.add (a' M) (K.neg (a M))) (Nn M)))))
          (K.mul (K.add h h) (K.add (sumN K (fun n => K.mul (a n) (Nn n)) M) (K.mul (a M) (Nn M))))
      have r : K.add (K.add (sumN K (fun n => K.mul (a' n) (a' n)) M) (K.mul (a' M) (a' M)))
          (K.add (sumN K (fun n => K.mul (x n) (K.mul (K.add (a' n) (a n)) (K.add (a' n) (a n)))) M)
            (K.mul (x M) (K.mul (K.add (a' M) (a M)) (K.add (a' M) (a M)))))
          = K.add (K.add (sumN K (fun n => K.mul (a' n) (a' n)) M)
              (sumN K (fun n => K.mul (x n) (K.mul (K.add (a' n) (a n)) (K.add (a' n) (a n)))) M))
            (K.add (K.mul (a' M) (a' M)) (K.mul (x M) (K.mul (K.add (a' M) (a M)) (K.add (a' M) (a M))))) := by lib_ring
      rw [r, ih, e]; lib_ring
  rw [gen, neutral]; lib_ring

end Gen

end SemiEnergy

#print axioms SemiEnergy.step_energy
#print axioms SemiEnergy.semi_energy
