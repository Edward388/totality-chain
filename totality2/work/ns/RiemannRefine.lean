/-
  ns/RiemannRefine.lean — T37 cycle 1876 (goal G860d2, piece a): Riemann sums under dyadic refinement, as exact
  identities over any commutative ring.
    sumN_pair     Σ_{i<2n} g_i = Σ_{k<n} (g_{2k} + g_{2k+1})
    refine_diff   with the fine step h' and the coarse step h' + h':
                  Σ_{i<2n} h'·g_i − Σ_{k<n} (h' + h')·f_k = Σ_{k<n} h'·((g_{2k} − f_k) + (g_{2k+1} − f_k))
  so the change of the Riemann sum from level j to level j + 1 is a sum of local differences of the integrands on
  each coarse cell — bounded by the coefficient convergence (RealCoef) and the time-Lipschitz bound (TimeLipN).
  Lean 4 core plus ns/AbelCount (sumN_congr).
-/
import ns.AbelCount

namespace RiemannRefine
open DetChain NSChain LibRing

section Gen
variable {R : Type} (K : CRing R)

theorem sumN_pair (g : Nat → R) : ∀ n, sumN K g (2 * n) = sumN K (fun k => K.add (g (2 * k)) (g (2 * k + 1))) n
  | 0 => rfl
  | n + 1 => by
    show K.add (K.add (sumN K g (2 * n)) (g (2 * n))) (g (2 * n + 1))
      = K.add (sumN K (fun k => K.add (g (2 * k)) (g (2 * k + 1))) n) (K.add (g (2 * n)) (g (2 * n + 1)))
    rw [sumN_pair g n]; lib_ring

theorem sumN_lin (f g : Nat → R) : ∀ n, K.add (sumN K f n) (K.neg (sumN K g n)) = sumN K (fun k => K.add (f k) (K.neg (g k))) n
  | 0 => by show K.add K.zero (K.neg K.zero) = K.zero; lib_ring
  | n + 1 => by
    show K.add (K.add (sumN K f n) (f n)) (K.neg (K.add (sumN K g n) (g n)))
      = K.add (sumN K (fun k => K.add (f k) (K.neg (g k))) n) (K.add (f n) (K.neg (g n)))
    rw [← sumN_lin f g n]; lib_ring

theorem refine_diff (h' : R) (f g : Nat → R) (n : Nat) :
    K.add (sumN K (fun i => K.mul h' (g i)) (2 * n)) (K.neg (sumN K (fun k => K.mul (K.add h' h') (f k)) n))
      = sumN K (fun k => K.mul h' (K.add (K.add (g (2 * k)) (K.neg (f k))) (K.add (g (2 * k + 1)) (K.neg (f k))))) n := by
  rw [sumN_pair K (fun i => K.mul h' (g i)) n, sumN_lin]
  exact AbelCount.sumN_congr K _ _ (fun k => by lib_ring) n

end Gen
end RiemannRefine

#print axioms RiemannRefine.sumN_pair
#print axioms RiemannRefine.sumN_lin
#print axioms RiemannRefine.refine_diff
