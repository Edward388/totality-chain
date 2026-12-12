/-
  lib/EulerCone.lean — T46 shared library: Euler characteristic of the mapping cone (commutative ring; dimensions or
  any additive invariants d_A, d_B : Nat → R). Cone^n = A^(n+1) ⊕ B^n, so with χ_N(d) = Σ_{n<N} (−1)^n d_n:
    sg, chi                  (−1)^n and the alternating partial sum
    sg_succ                  (−1)^(n+1) = −(−1)^n
    chi_shift                Σ_{n<N} (−1)^n d_(n+1) = −(χ_(N+1)(d) − d_0)
    euler_cone               χ_N(Cone) = χ_N(B) − χ_(N+1)(A) + d_A(0)
    euler_cone_bounded       if d_A(0) = 0 (A starts in degree 1 of the cone's range): χ_N(Cone) = χ_N(B) − χ_(N+1)(A)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.RingTac

namespace LibEulerCone
open DetChain LibRing

variable {R : Type} (K : CRing R)

def sg : Nat → R
  | 0 => K.one
  | n + 1 => K.neg (sg n)

def chi (d : Nat → R) : Nat → R
  | 0 => K.zero
  | n + 1 => K.add (chi d n) (K.mul (sg K n) (d n))

theorem sg_succ (n : Nat) : sg K (n + 1) = K.neg (sg K n) := rfl

/-- **Index shift.** -/
theorem chi_shift (d : Nat → R) : ∀ N,
    chi K (fun n => d (n + 1)) N = K.neg (K.add (chi K d (N + 1)) (K.neg (d 0)))
  | 0 => by show K.zero = K.neg (K.add (K.add K.zero (K.mul K.one (d 0))) (K.neg (d 0))); lib_ring
  | N + 1 => by
    show K.add (chi K (fun n => d (n + 1)) N) (K.mul (sg K N) (d (N + 1)))
      = K.neg (K.add (K.add (chi K d (N + 1)) (K.mul (K.neg (sg K N)) (d (N + 1)))) (K.neg (d 0)))
    rw [chi_shift d N]; lib_ring

theorem chi_add (d e : Nat → R) : ∀ N, chi K (fun n => K.add (d n) (e n)) N = K.add (chi K d N) (chi K e N)
  | 0 => by show K.zero = K.add K.zero K.zero; lib_ring
  | N + 1 => by
    show K.add (chi K (fun n => K.add (d n) (e n)) N) (K.mul (sg K N) (K.add (d N) (e N)))
      = K.add (K.add (chi K d N) (K.mul (sg K N) (d N))) (K.add (chi K e N) (K.mul (sg K N) (e N)))
    rw [chi_add d e N]; lib_ring

/-- **Euler characteristic of the cone.** -/
theorem euler_cone (dA dB : Nat → R) (N : Nat) :
    chi K (fun n => K.add (dA (n + 1)) (dB n)) N = K.add (K.add (chi K dB N) (K.neg (chi K dA (N + 1)))) (dA 0) := by
  rw [chi_add K (fun n => dA (n + 1)) dB N, chi_shift K dA N]; lib_ring

theorem euler_cone_bounded (dA dB : Nat → R) (h0 : dA 0 = K.zero) (N : Nat) :
    chi K (fun n => K.add (dA (n + 1)) (dB n)) N = K.add (chi K dB N) (K.neg (chi K dA (N + 1))) := by
  rw [euler_cone, h0]; lib_ring

end LibEulerCone

#print axioms LibEulerCone.sg_succ
#print axioms LibEulerCone.chi_shift
#print axioms LibEulerCone.chi_add
#print axioms LibEulerCone.euler_cone
#print axioms LibEulerCone.euler_cone_bounded
