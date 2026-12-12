/-
  lib/FrobOrbit.lean — T46 shared library: periodicity of the Frobenius orbit, in any commutative ring:
    pow_add'        b^(m+n) = b^m · b^n                (axiom-free, unlike core Nat.pow_add)
    fix_iter        x^p = x ⇒ x^(p^n) = x
    orbit_mul       c^(p^e) = c ⇒ c^(p^(e·m)) = c
    orbit_shift     c^(p^e) = c ⇒ c^(p^(m+e)) = c^(p^m)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TraceLinEv

namespace LibFrobOrbit
open DetChain LibRing

variable {R : Type} (K : CRing R)

theorem pow_add' (b m : Nat) : ∀ n, b ^ (m + n) = b ^ m * b ^ n
  | 0 => (Nat.mul_one _).symm
  | n + 1 => by
    show b ^ (m + n) * b = b ^ m * (b ^ n * b)
    rw [pow_add' b m n]; generalize b ^ m = u; generalize b ^ n = v; lib_nat

/-- **x^q = x ⇒ x^(q^n) = x.** -/
theorem fix_iter (q : Nat) (x : R) (h : pw K x q = x) : ∀ n, pw K x (q ^ n) = x
  | 0 => LibPtFrobRoot.pw_one K x
  | n + 1 => by
    show pw K x (q ^ n * q) = x
    rw [LibEuler.pw_mul_r, fix_iter q x h n, h]

/-- **c^(q^e) = c ⇒ c^(q^(e·m)) = c.** -/
theorem orbit_mul (q e : Nat) (c : R) (h : pw K c (q ^ e) = c) : ∀ m, pw K c (q ^ (e * m)) = c
  | 0 => LibPtFrobRoot.pw_one K c
  | m + 1 => by
    show pw K c (q ^ (e * m + e)) = c
    rw [pow_add', LibEuler.pw_mul_r, orbit_mul q e c h m, h]

/-- **c^(q^e) = c ⇒ c^(q^(m+e)) = c^(q^m).** -/
theorem orbit_shift (q e m : Nat) (c : R) (h : pw K c (q ^ e) = c) : pw K c (q ^ (m + e)) = pw K c (q ^ m) := by
  rw [pow_add', Nat.mul_comm, LibEuler.pw_mul_r, h]

end LibFrobOrbit

#print axioms LibFrobOrbit.pow_add'
#print axioms LibFrobOrbit.fix_iter
#print axioms LibFrobOrbit.orbit_mul
#print axioms LibFrobOrbit.orbit_shift
