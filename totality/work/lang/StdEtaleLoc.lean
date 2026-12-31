/-
  lang/StdEtaleLoc — LGL Shimura step, piece E1 (the standard étale form R[x]_g/(f) with a localisation). A standard
  étale algebra is R[x]_g/(f) where f' becomes invertible after inverting g; at the level of certificates this is
      a f + b f' = g^k                                                                            (LocCert)
  for some a, b and k. Then at every point x where f(x) = 0 and g(x) is invertible (g(x) u = 1), the Jacobian f'(x) is
  invertible with inverse b(x) u^k:
      f'(x) · (b(x) u^k) = 1                                                                      (loc_unit)
  and a plain certificate a f + b f' = 1 is the case g = 1 (cert_one; lang/StdEtale). So the points of Spec R[x]_g/(f)
  are unramified, as for lang/StdEtaleGeo.
    pwr, pwr_mul, one_pwr, loc_unit, cert_one and the ring identities m1–m3
  Lean 4 core plus lib/RingTac; proofs by hand (lib_ring), no axioms.
-/
import DetChain
import lib.RingTac

namespace StdEtaleLoc

open DetChain LibRing

section
variable {R : Type} (K : CRing R)

/-- x^k. -/
def pwr (x : R) : Nat → R
  | 0 => K.one
  | k + 1 => K.mul (pwr x k) x

theorem m1 (a b c d : R) : K.mul (K.mul a b) (K.mul c d) = K.mul (K.mul a c) (K.mul b d) := by lib_ring
theorem m2 : K.mul K.one K.one = (K.one : R) := by lib_ring

/-- (x u)^k = x^k u^k. -/
theorem pwr_mul (x u : R) : ∀ k, pwr K (K.mul x u) k = K.mul (pwr K x k) (pwr K u k)
  | 0 => m2 K |>.symm
  | k + 1 => by
    show K.mul (pwr K (K.mul x u) k) (K.mul x u) = K.mul (K.mul (pwr K x k) x) (K.mul (pwr K u k) u)
    rw [pwr_mul x u k]
    exact m1 K _ _ x u

theorem one_pwr : ∀ k, pwr K K.one k = (K.one : R)
  | 0 => rfl
  | k + 1 => by
    show K.mul (pwr K K.one k) K.one = K.one
    rw [one_pwr k]
    exact m2 K

theorem m3 (f fx a b uk : R) : K.mul fx (K.mul b uk) = K.add (K.mul (K.add (K.mul a f) (K.mul b fx)) uk) (K.neg (K.mul (K.mul a f) uk)) := by
  lib_ring

/-- **at a zero of f where g is a unit, f' is a unit with inverse b u^k.** -/
theorem loc_unit (f fx a b g u : R) (k : Nat) (hc : K.add (K.mul a f) (K.mul b fx) = pwr K g k)
    (hf : f = K.zero) (hu : K.mul g u = K.one) : K.mul fx (K.mul b (pwr K u k)) = K.one := by
  rw [m3 K f fx a b (pwr K u k), hc, ← pwr_mul, hu, one_pwr, hf]
  lib_ring

/-- the case g = 1 is the plain certificate a f + b f' = 1. -/
theorem cert_one (f fx a b : R) (hc : K.add (K.mul a f) (K.mul b fx) = K.one) (k : Nat) :
    K.add (K.mul a f) (K.mul b fx) = pwr K K.one k := by
  rw [one_pwr, hc]

end

end StdEtaleLoc

#print axioms StdEtaleLoc.pwr
#print axioms StdEtaleLoc.m1
#print axioms StdEtaleLoc.m2
#print axioms StdEtaleLoc.pwr_mul
#print axioms StdEtaleLoc.one_pwr
#print axioms StdEtaleLoc.m3
#print axioms StdEtaleLoc.loc_unit
#print axioms StdEtaleLoc.cert_one
