/-
  ns/TriadBound.lean — T37 cycle 45: the size of one triad's transfer, by Cauchy–Schwarz.

  Lean 4 core plus ns/CFKernel (dot, cauchy_schwarz3, Cone, Le). For one term of the Fourier–Galerkin
  trilinear form, T = (u_p·k_q)(v_q·w_r),
      T² ≤ (|u_p|²|k_q|²)(|v_q|²|w_r|²)       (squares; no square roots needed)
  With w_r = |k_r|² u_r (enstrophy weight) this is the triad form of |dZ/dt| ≲ Σ |k_q||k_r|²|u_p||u_q||u_r|,
  the discrete local-existence estimate (Z' ≤ C Z^{3/2}-type), and with ns/Stretch3D it is attained up
  to constants by an explicit triad. What it cannot give is a bound uniform in the number of triads
  (R1-gap).
    le_mul_both    0 ≤ a ≤ b, 0 ≤ c ≤ d ⇒ ac ≤ bd (in a cone with the needed nonnegativity)
    triad_sq_bound T² ≤ (u·u)(k·k)(v·v)(w·w)
-/
import ns.CFKernel

namespace TriadBound
open DetChain NSChain CFKernel

section Ring
variable {R : Type} (K : CRing R)

theorem le_mul_both (P : Cone K) (a b c d : R) (ha : P.nn a) (hd : P.nn d)
    (h1 : Le K P a b) (h2 : Le K P c d) : Le K P (K.mul a c) (K.mul b d) := by
  cases h1 with
  | intro e1 h1 =>
    cases h2 with
    | intro e2 h2 =>
      -- b d = (a + e1)(c + e2)... use: a c + (a e2 + e1 d) = a d + e1 d = b d
      refine ⟨K.add (K.mul a e2) (K.mul e1 d), P.nn_add _ _ (P.nn_mul _ _ ha h2.1) (P.nn_mul _ _ h1.1 hd), ?_⟩
      rw [← K.add_assoc, ← K.distrib, h2.2, ← right_distrib K, h1.2]

/-- **One triad term, squared, is bounded by the product of the squared norms.** -/
theorem triad_sq_bound (P : Cone K) (u k v w : V R) :
    Le K P (K.mul (K.mul (dot K u k) (dot K u k)) (K.mul (dot K v w) (dot K v w)))
      (K.mul (K.mul (dot K u u) (dot K k k)) (K.mul (dot K v v) (dot K w w))) := by
  have nnd : ∀ a : V R, P.nn (dot K a a) := fun a => by
    unfold dot; exact P.nn_add _ _ (P.nn_add _ _ (P.nn_sq _) (P.nn_sq _)) (P.nn_sq _)
  exact le_mul_both K P _ _ _ _ (P.nn_sq _) (P.nn_mul _ _ (nnd v) (nnd w))
    (cauchy_schwarz3 K P u k) (cauchy_schwarz3 K P v w)

end Ring

end TriadBound

#print axioms TriadBound.le_mul_both
#print axioms TriadBound.triad_sq_bound
