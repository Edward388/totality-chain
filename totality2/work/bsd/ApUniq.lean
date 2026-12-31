/-
  bsd/ApUniq.lean — T39 goal BB-1g (a_p of y^2 = x^3 - x is pinned down by its residue): two integers a, b with
  a^2 <= 4P, b^2 <= 4P and P | a - b are equal once P > 16 (uniq: (a - b)^2 <= 2a^2 + 2b^2 <= 16 P < P^2 unless
  a = b). With the Hasse bound bsd/JacHasse.hasse32 this gives: at every prime p = 2j + 17, a_p(E32) is the only
  integer b in the Hasse range b^2 <= 4p with a_p(E32) = b mod p (ap32_det). The residues themselves are
  bsd/ApHasse32 (a_p = (-1)^((p+1)/2) (p-1)/2-binomial sum mod p) and bsd/ApGauss32 (the central binomial
  coefficient), so a_p(E32) is determined at every prime p > 16 by a finite computation.
    uniq       a^2, b^2 <= 4 (q + 17), a - b = (q + 17) c  ->  a = b
    ap32_det   b^2 <= 4p and a_p(E32) - b = p c  ->  a_p(E32) = b   (p = k (j + 7) + 1 = 2j + 17)
  Lean 4 core plus bsd/JacHasse. Proofs by hand.
-/
import bsd.JacHasse

namespace ApUniq
open DetChain LibRing LibSum LibSemi LibMod LibZp LibEulerCrit LibLeg LibLegSum LibSqrt LibQuadSum LibChar JacTwist

/-- **Two integers in the Hasse range that agree modulo P > 16 are equal.** -/
theorem uniq (q : Nat) (a b c : Int)
    (ha : Int.NonNeg (4 * (Int.ofNat q + 17) - a * a)) (hb : Int.NonNeg (4 * (Int.ofNat q + 17) - b * b))
    (hc : a - b = (Int.ofNat q + 17) * c) : a = b := by
  have h16 : Int.NonNeg (16 * (Int.ofNat q + 17) - (a - b) * (a - b)) := by
    have e : 16 * (Int.ofNat q + 17) - (a - b) * (a - b)
        = 2 * (4 * (Int.ofNat q + 17) - a * a) + 2 * (4 * (Int.ofNat q + 17) - b * b) + (a + b) * (a + b) := by
      lib_int
    rw [e]
    exact JacHasse.nn_add (JacHasse.nn_add (JacHasse.nn_mul (Int.NonNeg.mk 2) ha) (JacHasse.nn_mul (Int.NonNeg.mk 2) hb))
      (JacHasse.nn_sq _)
  rw [hc] at h16
  have ab : a = (a - b) + b := by lib_int
  have hX : ∀ n : Nat, Int.NonNeg ((Int.ofNat q + 17) * (Int.ofNat n * Int.ofNat n + 2 * Int.ofNat n) + Int.ofNat q) :=
    fun n => JacHasse.nn_add (JacHasse.nn_mul (Int.NonNeg.mk (q + 17))
      (JacHasse.nn_add (JacHasse.nn_sq _) (JacHasse.nn_mul (Int.NonNeg.mk 2) (Int.NonNeg.mk n)))) (Int.NonNeg.mk q)
  have fin : ∀ n : Nat, Int.NonNeg (16 * (Int.ofNat q + 17)
      - ((Int.ofNat q + 17) * (Int.ofNat n + 1)) * ((Int.ofNat q + 17) * (Int.ofNat n + 1))) → False := by
    intro n h
    have e : 16 * (Int.ofNat q + 17) - ((Int.ofNat q + 17) * (Int.ofNat n + 1)) * ((Int.ofNat q + 17) * (Int.ofNat n + 1))
        = (Int.ofNat q + 17) * (-((Int.ofNat q + 17) * (Int.ofNat n * Int.ofNat n + 2 * Int.ofNat n) + Int.ofNat q) - 1) := by
      lib_int
    rw [e] at h
    have hz := JacHasse.nn_cancel (q + 16) _ h
    have s := JacHasse.nn_add hz (hX n)
    have e2 : -((Int.ofNat q + 17) * (Int.ofNat n * Int.ofNat n + 2 * Int.ofNat n) + Int.ofNat q) - 1
        + ((Int.ofNat q + 17) * (Int.ofNat n * Int.ofNat n + 2 * Int.ofNat n) + Int.ofNat q) = -1 := by
      lib_int
    rw [e2] at s
    cases s
  cases c with
  | ofNat n =>
    cases n with
    | zero =>
      rw [ab, hc]
      show (Int.ofNat q + 17) * 0 + b = b
      lib_int
    | succ n => exact (fin n h16).elim
  | negSucc n =>
    have e : Int.negSucc n = -(Int.ofNat n + 1) := rfl
    rw [e] at h16
    have e3 : 16 * (Int.ofNat q + 17) - ((Int.ofNat q + 17) * -(Int.ofNat n + 1)) * ((Int.ofNat q + 17) * -(Int.ofNat n + 1))
        = 16 * (Int.ofNat q + 17) - ((Int.ofNat q + 17) * (Int.ofNat n + 1)) * ((Int.ofNat q + 17) * (Int.ofNat n + 1)) := by
      lib_int
    rw [e3] at h16
    exact (fin n h16).elim

/-- **a_p(E32) is the only integer in the Hasse range with its residue, at every prime p = 2j + 17.** -/
theorem ap32_det (j : Nat) (hp : Prime1 (k (j + 7))) (b c : Int)
    (hb : Int.NonNeg (4 * Int.ofNat (k (j + 7) + 1) - b * b))
    (hc : Open.BSDF.ap BB1Stmt.e32 (k (j + 7) + 1) - b = Int.ofNat (k (j + 7) + 1) * c) :
    Open.BSDF.ap BB1Stmt.e32 (k (j + 7) + 1) = b := by
  have eP : Int.ofNat (k (j + 7) + 1) = Int.ofNat (2 * j) + 17 := rfl
  have ha := JacHasse.hasse32 (j + 7) hp
  rw [eP] at ha hb hc
  exact uniq (2 * j) _ b c ha hb hc

end ApUniq

#print axioms ApUniq.uniq
#print axioms ApUniq.ap32_det
