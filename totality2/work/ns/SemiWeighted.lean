/-
  ns/SemiWeighted.lean — T37 cycle 814 (goal G525): the weighted energy identity of the semi-implicit scheme over any
  commutative ring: with weights w_n and a'_n − a_n = −x_n(a'_n + a_n) + hN_n,
    Σ w(a'² − a²) + Σ w x (a' + a)² = h Σ w (a' − a) N + 2h Σ w a N            (exact).
  For w ≡ 1 and a neutral nonlinearity the last sum vanishes (SemiEnergy); for the dyadic model with w_n = 4ⁿ it is
  the flux sum Σ (w_{n+1} − w_n)·flux_n, the term the large-data argument controls.

  Lean 4 core plus ns/SemiEnergy (step_energy), lib/RingTac.
    semi_weighted   the identity
-/
import ns.SemiEnergy

namespace SemiWeighted
open DetChain NSChain LibRing SemiEnergy

section Gen
variable {R : Type} (K : CRing R)

theorem semi_weighted (w a a' x Nn : Nat → R) (h : R)
    (st : ∀ n, K.add (a' n) (K.neg (a n)) = K.add (K.neg (K.mul (x n) (K.add (a' n) (a n)))) (K.mul h (Nn n))) :
    ∀ N, K.add (sumN K (fun n => K.mul (w n) (K.add (K.mul (a' n) (a' n)) (K.neg (K.mul (a n) (a n))))) N)
        (sumN K (fun n => K.mul (w n) (K.mul (x n) (K.mul (K.add (a' n) (a n)) (K.add (a' n) (a n))))) N)
      = K.add (K.mul h (sumN K (fun n => K.mul (w n) (K.mul (K.add (a' n) (K.neg (a n))) (Nn n))) N))
          (K.mul (K.add h h) (sumN K (fun n => K.mul (w n) (K.mul (a n) (Nn n))) N))
  | 0 => by show K.add K.zero K.zero = K.add (K.mul h K.zero) (K.mul (K.add h h) K.zero); lib_ring
  | N + 1 => by
    have ih := semi_weighted w a a' x Nn h st N
    have e := step_energy K (a N) (a' N) (x N) (K.mul h (Nn N)) (st N)
    show K.add (K.add (sumN K (fun n => K.mul (w n) (K.add (K.mul (a' n) (a' n)) (K.neg (K.mul (a n) (a n))))) N)
          (K.mul (w N) (K.add (K.mul (a' N) (a' N)) (K.neg (K.mul (a N) (a N))))))
        (K.add (sumN K (fun n => K.mul (w n) (K.mul (x n) (K.mul (K.add (a' n) (a n)) (K.add (a' n) (a n))))) N)
          (K.mul (w N) (K.mul (x N) (K.mul (K.add (a' N) (a N)) (K.add (a' N) (a N))))))
      = K.add (K.mul h (K.add (sumN K (fun n => K.mul (w n) (K.mul (K.add (a' n) (K.neg (a n))) (Nn n))) N)
            (K.mul (w N) (K.mul (K.add (a' N) (K.neg (a N))) (Nn N)))))
          (K.mul (K.add h h) (K.add (sumN K (fun n => K.mul (w n) (K.mul (a n) (Nn n))) N) (K.mul (w N) (K.mul (a N) (Nn N)))))
    -- per mode: w(a'² − a²) + w x s² = w·(h(a'−a)N + 2haN), from step_energy
    have m1 : K.add (K.mul (w N) (K.add (K.mul (a' N) (a' N)) (K.neg (K.mul (a N) (a N)))))
        (K.mul (w N) (K.mul (x N) (K.mul (K.add (a' N) (a N)) (K.add (a' N) (a N)))))
        = K.add (K.mul h (K.mul (w N) (K.mul (K.add (a' N) (K.neg (a N))) (Nn N))))
          (K.mul (K.add h h) (K.mul (w N) (K.mul (a N) (Nn N)))) := by
      have t : K.add (K.mul (w N) (K.add (K.mul (a' N) (a' N)) (K.neg (K.mul (a N) (a N)))))
          (K.mul (w N) (K.mul (x N) (K.mul (K.add (a' N) (a N)) (K.add (a' N) (a N)))))
          = K.add (K.mul (w N) (K.add (K.add (K.mul (a' N) (a' N)) (K.mul (x N) (K.mul (K.add (a' N) (a N)) (K.add (a' N) (a N)))))
              (K.neg (K.mul (a N) (a N))))) K.zero := by lib_ring
      rw [t, e]; lib_ring
    have r : K.add (K.add (sumN K (fun n => K.mul (w n) (K.add (K.mul (a' n) (a' n)) (K.neg (K.mul (a n) (a n))))) N)
          (K.mul (w N) (K.add (K.mul (a' N) (a' N)) (K.neg (K.mul (a N) (a N))))))
        (K.add (sumN K (fun n => K.mul (w n) (K.mul (x n) (K.mul (K.add (a' n) (a n)) (K.add (a' n) (a n))))) N)
          (K.mul (w N) (K.mul (x N) (K.mul (K.add (a' N) (a N)) (K.add (a' N) (a N))))))
        = K.add (K.add (sumN K (fun n => K.mul (w n) (K.add (K.mul (a' n) (a' n)) (K.neg (K.mul (a n) (a n))))) N)
            (sumN K (fun n => K.mul (w n) (K.mul (x n) (K.mul (K.add (a' n) (a n)) (K.add (a' n) (a n))))) N))
          (K.add (K.mul (w N) (K.add (K.mul (a' N) (a' N)) (K.neg (K.mul (a N) (a N)))))
            (K.mul (w N) (K.mul (x N) (K.mul (K.add (a' N) (a N)) (K.add (a' N) (a N)))))) := by lib_ring
    rw [r, ih, m1]; lib_ring

end Gen

end SemiWeighted

#print axioms SemiWeighted.semi_weighted
