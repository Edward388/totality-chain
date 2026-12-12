/-
  bsd/HalfMu.lean — T39 goal G906a4-3d2e (measure): the halving bounds of bsd/HalfStep in the squared-height measure
  μ = u² + d⁴ used by bsd/DescNat. If p² ≤ c·A, D⁴ ≤ c·A, A² = u ≥ 1, then
      (p² + D⁴)² ≤ (2c)²·(u² + d⁴),
  i.e. μ(R)² ≤ 4c²·μ(P) (c = 8n⁴). Over any cone; le_nat moves an inequality of naturals out of the integer cone.
    mu_step, le_nat
  Lean 4 core plus ns/TriadBound, ns/ForceSob, ns/IntOrd.
-/
import ns.TriadBound
import ns.ForceSob
import ns.IntOrd

namespace HalfMu
open DetChain NSChain LibRing DyadicLarge

section Gen
variable {R : Type} (K : CRing R) (P : Cone K)

theorem mu_step (p2 D4 A u d4 c : R) (hp : Le K P p2 (K.mul c A)) (hD : Le K P D4 (K.mul c A))
    (hA : K.mul A A = u) (nA : P.nn A) (nc : P.nn c) (np : P.nn p2) (nD : P.nn D4) (hu : Le K P K.one u)
    (nd : P.nn d4) :
    Le K P (K.mul (K.add p2 D4) (K.add p2 D4)) (K.mul (K.mul (K.add c c) (K.add c c)) (K.add (K.mul u u) d4)) := by
  have nX : P.nn (K.add p2 D4) := P.nn_add _ _ np nD
  have nY : P.nn (K.add (K.mul c A) (K.mul c A)) := P.nn_add _ _ (P.nn_mul _ _ nc nA) (P.nn_mul _ _ nc nA)
  have hX := le_add' K P _ _ _ _ hp hD
  have h2 := TriadBound.le_mul_both K P _ _ _ _ nX nY hX hX
  have e : K.mul (K.add (K.mul c A) (K.mul c A)) (K.add (K.mul c A) (K.mul c A))
      = K.mul (K.mul (K.add c c) (K.add c c)) u := by
    rw [← hA]; lib_ring
  rw [e] at h2
  have nu : P.nn u := by rw [← hA]; exact P.nn_sq A
  have u1 : Le K P u (K.mul u u) := by
    have m := ForceSob.le_mul_right' K P hu nu
    have e1 : K.mul K.one u = u := by lib_ring
    rw [e1] at m
    exact m
  have u2 : Le K P u (K.add (K.mul u u) d4) := le_trans' K P _ _ _ u1 ⟨d4, nd, rfl⟩
  have n4 : P.nn (K.mul (K.add c c) (K.add c c)) := P.nn_sq _
  exact le_trans' K P _ _ _ h2 (le_mul_nn K P _ _ _ n4 u2)

end Gen

theorem le_nat (a b : Nat) (h : Le LibInt.intR IntOrd.intCone (Int.ofNat a) (Int.ofNat b)) : a ≤ b :=
  match h with
  | ⟨_, ⟨k, hk⟩, e⟩ => by
    rw [hk] at e
    have e2 : Int.ofNat (a + k) = Int.ofNat b := e
    rw [← Int.ofNat.inj e2]
    exact Nat.le_add_right a k

end HalfMu

#print axioms HalfMu.mu_step
#print axioms HalfMu.le_nat
