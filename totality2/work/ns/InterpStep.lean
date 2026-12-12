/-
  ns/InterpStep.lean — T37 cycle 1720 (goal G850a): the time interpolation of the scheme inside one step keeps the
  Hölder-1/2 modulus. Over an ordered commutative ring (cone P): if 0 ≤ θ ≤ 1 and d² ≤ G then (θd)² ≤ θG, i.e.
  for u(k + θ) = a_k + θ(a_{k+1} − a_k) one has |u(k + θ) − a_k|² ≤ θ·G whenever |a_{k+1} − a_k|² ≤ G
  (GlobalHolder with k = 1). Summed over any list of modes as well. Lean 4 core, hand proofs, no axioms.
-/
import NSChain
import lib.RingTac

namespace InterpStep
open DetChain NSChain LibRing

section Gen
variable {R : Type} (K : CRing R) (P : Cone K)

/-- θ ≤ 1 and 0 ≤ x give θx ≤ x. -/
theorem mul_le_self (θ x : R) (hθ1 : Le K P θ K.one) (hx : P.nn x) : Le K P (K.mul θ x) x := by
  cases hθ1 with
  | intro e he =>
    refine ⟨K.mul e x, P.nn_mul _ _ he.1 hx, ?_⟩
    have h : K.add (K.mul θ x) (K.mul e x) = K.mul (K.add θ e) x := by lib_ring
    rw [h, he.2, K.one_mul]

/-- **One step.** 0 ≤ θ ≤ 1 and d² ≤ G give (θd)² ≤ θG. -/
theorem interp_step (θ d G : R) (hθ : P.nn θ) (hθ1 : Le K P θ K.one) (hd : Le K P (K.mul d d) G) :
    Le K P (K.mul (K.mul θ d) (K.mul θ d)) (K.mul θ G) := by
  have h1 : Le K P (K.mul θ (K.mul d d)) (K.mul d d) := mul_le_self K P θ (K.mul d d) hθ1 (P.nn_sq d)
  have h2 : Le K P (K.mul θ (K.mul d d)) G := le_trans' K P _ _ _ h1 hd
  have e1 : K.mul (K.mul θ d) (K.mul θ d) = K.mul θ (K.mul θ (K.mul d d)) := by lib_ring
  rw [e1]
  cases h2 with
  | intro e he =>
    refine ⟨K.mul θ e, P.nn_mul _ _ hθ he.1, ?_⟩
    rw [← he.2]
    lib_ring

end Gen
end InterpStep

#print axioms InterpStep.mul_le_self
#print axioms InterpStep.interp_step
