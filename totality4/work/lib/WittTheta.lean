/-
  lib/WittTheta.lean — T46 shared library: the ghost component w_n as Fontaine's map θ modulo p^(n+1), read on lifts.
  Over any commutative ring B, θ_n(x̂) = w_n(x̂) mod p^(n+1) depends only on x̂ mod p (coordinatewise) and is additive
  and multiplicative for the Witt operations, also when the Witt sum or product is only known mod p.
    theta_lift        x̂ ≡ ŷ mod p (coordinates ≤ n)  ⇒  w_n(x̂) ≡ w_n(ŷ) mod p^(n+1)
    theta_add         ĉ ≡ â + b̂ mod p (Witt sum)      ⇒  w_n(ĉ) ≡ w_n(â) + w_n(b̂) mod p^(n+1)
    theta_mul         ĉ ≡ â · b̂ mod p (Witt product)  ⇒  w_n(ĉ) ≡ w_n(â) · w_n(b̂) mod p^(n+1)
    theta_teich       w_n([a]) = a^(p^n)
  Here p = k + 2 is prime.  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.WittGhostCong

namespace LibWittTheta
open DetChain LibRing LibZp LibGhostInt LibWittAny LibWittVT LibFrobLift LibWittGhostCong

variable {R : Type} (K : CRing R) (k : Nat) (hp : Prime1 (k + 1))

include hp in
theorem theta_lift (x y : Nat → R) (n : Nat) (h : ∀ i, i < n + 1 → Div K (castN K (k + 2)) 1 (sub K (x i) (y i))) :
    Div K (castN K (k + 2)) (n + 1) (sub K (ghost K k x n) (ghost K k y n)) :=
  ghost_of_cong K k hp x y n h

/-- **θ is additive.** -/
theorem theta_add (a b c : Nat → R) (n : Nat)
    (h : ∀ i, i < n + 1 → Div K (castN K (k + 2)) 1 (sub K (c i) (wadd hp K a b i))) :
    Div K (castN K (k + 2)) (n + 1) (sub K (ghost K k c n) (K.add (ghost K k a n) (ghost K k b n))) := by
  rw [← wghost_add hp K a b n]
  exact ghost_of_cong K k hp c _ n h

/-- **θ is multiplicative.** -/
theorem theta_mul (a b c : Nat → R) (n : Nat)
    (h : ∀ i, i < n + 1 → Div K (castN K (k + 2)) 1 (sub K (c i) (wmul hp K a b i))) :
    Div K (castN K (k + 2)) (n + 1) (sub K (ghost K k c n) (K.mul (ghost K k a n) (ghost K k b n))) := by
  rw [← wghost_mul hp K a b n]
  exact ghost_of_cong K k hp c _ n h

theorem theta_teich (a : R) (n : Nat) : ghost K k (teich K a) n = pw K a (Nat.pow (k + 2) n) := ghost_teich K k a n

end LibWittTheta

#print axioms LibWittTheta.theta_lift
#print axioms LibWittTheta.theta_add
#print axioms LibWittTheta.theta_mul
#print axioms LibWittTheta.theta_teich
