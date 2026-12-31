/-
  lib/SU2Cassini.lean — T46 shared library, cycle 572 (G277′, G276): Cassini identity for characters, small values of Haar moments (Catalan).

  any commutative ring:
    cassini      χ_{n+1}² − χ_n χ_{n+2} = d^{n+1}
  natural numbers (SU(2), d = 1):
    haar_moments pcN 2 0 = 1, pcN 4 0 = 2, pcN 6 0 = 5, pcN 8 0 = 14, pcN 10 0 = 42   (∫ tⁿ = Catalan numbers)
    pcN_zero_succ pcN (n+1) 0 = pcN n 1
  Lean 4 core only, no axioms.
-/
import lib.SU2CGSupp

namespace LibSU2Cassini
open DetChain LibRing LibSU2Char LibSU2Nat

variable {R : Type} (K : CRing R) (t d : R)

/-- **χ_{n+1}² − χ_nχ_{n+2} = d^{n+1}.** -/
theorem cassini : ∀ n, K.add (K.mul (chi K t d (n + 1)) (chi K t d (n + 1))) (K.neg (K.mul (chi K t d n) (chi K t d (n + 2)))) = pw K d (n + 1)
  | 0 => by
    show K.add (K.mul (K.add (K.mul t K.one) (K.neg (K.mul d K.zero))) (K.add (K.mul t K.one) (K.neg (K.mul d K.zero))))
      (K.neg (K.mul K.one (K.add (K.mul t (K.add (K.mul t K.one) (K.neg (K.mul d K.zero)))) (K.neg (K.mul d K.one))))) = K.mul K.one d
    lib_ring
  | n + 1 => by
    have ih := cassini n
    have r1 : chi K t d (n + 1 + 2) = K.add (K.mul t (chi K t d (n + 2))) (K.neg (K.mul d (chi K t d (n + 1)))) := rfl
    have r0 : chi K t d (n + 2) = K.add (K.mul t (chi K t d (n + 1))) (K.neg (K.mul d (chi K t d n))) := rfl
    show K.add (K.mul (chi K t d (n + 2)) (chi K t d (n + 2))) (K.neg (K.mul (chi K t d (n + 1)) (chi K t d (n + 1 + 2)))) = K.mul (pw K d (n + 1)) d
    rw [r1, ← ih, r0]
    generalize chi K t d (n + 1) = a; generalize chi K t d n = b
    lib_ring

theorem pcN_zero_succ (n : Nat) : pcN (n + 1) 0 = pcN n 1 := rfl

/-- **SU(2) Haar moments = Catalan numbers.** -/
theorem haar_moments : pcN 2 0 = 1 ∧ pcN 4 0 = 2 ∧ pcN 6 0 = 5 ∧ pcN 8 0 = 14 ∧ pcN 10 0 = 42 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end LibSU2Cassini

#print axioms LibSU2Cassini.cassini
#print axioms LibSU2Cassini.haar_moments

#print axioms LibSU2Cassini.pcN_zero_succ
