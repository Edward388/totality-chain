/-
  bsd/EulerMatch.lean — T39 goal BB-1n (the Euler factors of E32: y^2 = x^3 - x match those of its Hecke character,
  prime by prime, as integer coefficient identities). With psi(pi) = the primary associate of pi (bsd/GaussPrimary):
    - split p = 1 mod 4 (p = k m + 1, bsd/ApPrimary): there is a primary pi = a + b i with
          pi * conj(pi) = p   and   pi + conj(pi) = a_p(E32),
      so 1 - a_p T + p T^2 = (1 - pi T)(1 - conj(pi) T) (split_factor);
    - inert p = 3 mod 4 (bsd/BB1c): psi(p) = -p is primary and a_p(E32) = 0, so 1 - a_p T + p T^2 = 1 - psi(p) T^2,
      the factor of the inert prime of norm p^2 (inert_factor).
  Gaussian integers are pairs of integers here (gmul, gconj, Primary as in GaussPrimary).
    norm_real     pi * conj(pi) = (a^2 + b^2, 0)
    trace_real    pi + conj(pi) = (2a, 0)
    split_factor, inert_factor
  Lean 4 core plus bsd/ApPrimary, bsd/BB1c. Proofs by hand.
-/
import bsd.ApPrimary
import bsd.BB1c

namespace EulerMatch
open Open.BSDF DetChain LibRing LibSum LibSemi LibMod LibZp LibEulerCrit LibLeg LibLegSum LibSqrt CntFold CntZN BB1Stmt LibInt

/-- Gaussian product of integer pairs. -/
def gmul (u v : Int × Int) : Int × Int := (u.1 * v.1 - u.2 * v.2, u.1 * v.2 + u.2 * v.1)

/-- Gaussian sum of integer pairs. -/
def gadd (u v : Int × Int) : Int × Int := (u.1 + v.1, u.2 + v.2)

/-- Complex conjugate. -/
def gconj (u : Int × Int) : Int × Int := (u.1, -u.2)

/-- x + y i is primary: y even and x + y = 1 mod 4. -/
def Primary (u : Int × Int) : Prop := ∃ c w : Int, u.2 = 2 * c ∧ u.1 + u.2 = 1 + 4 * w

/-- **pi conj(pi) = (a^2 + b^2, 0).** -/
theorem norm_real (a b : Int) : gmul (a, b) (gconj (a, b)) = (a * a + b * b, 0) := by
  have e1 : a * a - b * -b = a * a + b * b := by lib_int
  have e2 : a * -b + b * a = 0 := by lib_int
  show (a * a - b * -b, a * -b + b * a) = (a * a + b * b, 0)
  rw [e1, e2]

/-- **pi + conj(pi) = (2a, 0).** -/
theorem trace_real (a b : Int) : gadd (a, b) (gconj (a, b)) = (2 * a, 0) := by
  have e1 : a + a = 2 * a := by lib_int
  have e2 : b + -b = 0 := by lib_int
  show (a + a, b + -b) = (2 * a, 0)
  rw [e1, e2]

/-- **Split primes p = 1 mod 4: a primary pi with pi conj(pi) = p and pi + conj(pi) = a_p(E32).** -/
theorem split_factor (m : Nat) (hp : Prime1 (k m)) (j : Nat) (hm : m + 1 = 2 * j) :
    ∃ pi : Int × Int, Primary pi ∧ gmul pi (gconj pi) = (Int.ofNat (k m + 1), 0) ∧
      gadd pi (gconj pi) = (Open.BSDF.ap BB1Stmt.e32 (k m + 1), 0) := by
  obtain ⟨a, b, c, w, hab, hb, hw, hap⟩ := ApPrimary.ap_primary m hp j hm
  refine ⟨(a, b), ⟨c, w, hb, hw⟩, ?_, ?_⟩
  · rw [norm_real, hab]
  · rw [trace_real, hap]

/-- **Inert primes p = 3 mod 4: psi(p) = -p is primary, a_p(E32) = 0 and p = -psi(p).** -/
theorem inert_factor (p : Nat) (hp : Prime p) (h4 : p % 4 = 3) :
    Primary (-(Int.ofNat p), 0) ∧ Open.BSDF.ap BB1Stmt.e32 p = 0 ∧ Int.ofNat p = -(-(Int.ofNat p)) := by
  have hap := BB1c.ap32_inert p hp h4
  have hf := BB1c.p_form p h4
  have e3 : Int.ofNat p = -(-(Int.ofNat p)) := by
    generalize Int.ofNat p = x
    lib_int
  refine ⟨?_, hap, e3⟩
  generalize dv 4 p = q at hf
  rw [hf]
  have e : Int.ofNat (4 * q + 3) = 4 * Int.ofNat q + 3 := rfl
  refine ⟨0, -(Int.ofNat q) - 1, rfl, ?_⟩
  show -(Int.ofNat (4 * q + 3)) + 0 = 1 + 4 * (-(Int.ofNat q) - 1)
  rw [e]
  generalize Int.ofNat q = y
  lib_int

end EulerMatch

#print axioms EulerMatch.gmul
#print axioms EulerMatch.gadd
#print axioms EulerMatch.gconj
#print axioms EulerMatch.Primary
#print axioms EulerMatch.norm_real
#print axioms EulerMatch.trace_real
#print axioms EulerMatch.split_factor
#print axioms EulerMatch.inert_factor
