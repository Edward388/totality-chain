/-
  bsd/ApTwoSq.lean — T39 goal BB-1j (the trace of y^2 = x^3 - x at a split prime, from p = a^2 + b^2): for a prime
  p = 2m + 3 with p = 1 mod 4 (m + 1 = 2j) and integers a, b with
      a^2 + b^2 = p,   a odd (a = 2r + 1),   2a = p + 1 mod 8 (2a = p + 1 + 8 q'),
  the trace is a_p(E32) = 2a (ap_two_sq). So a_p(E32) is given at every split prime by the representation of p as
  a sum of two squares, with the sign fixed by the congruence modulo 8.
  Proof: A = a_p has A^2 + B^2 = 4p (bsd/JacTwoSq.two_sq_ap), and c = 2a, d = 2b have c^2 + d^2 = 4p. Then
  (A d - B c)(A d + B c) = p * 4 (A^2 - c^2) vanishes in Z/p, so p divides A d - B c or A d + B c (lib/ZpField.zp_noZD,
  bsd/CastDvd.int_dvd); in either case p divides the companion A c + B d or A c - B d as well, and
  bsd/TwoSqInt.pin gives A in {c, -c, d, -d} (four). A = -c and A = +-d contradict A = p + 1 mod 8
  (bsd/ApMod8.ap_mod8): the first gives an odd number equal to 0, the others make b odd, so a^2 + b^2 = 2 mod 4.
    odd_nat, odd_ne    2y + 1 /= 0
    cP, core, four     A in {c, -c, d, -d}
    ap_two_sq          the statement
  Lean 4 core plus bsd/JacTwoSq, bsd/ApMod8, bsd/CastDvd, bsd/TwoSqInt, lib/FFInst, lib/CastZ. Proofs by hand.
-/
import bsd.JacTwoSq
import bsd.ApMod8
import bsd.CastDvd
import bsd.TwoSqInt
import lib.FFInst
import lib.CastZ

namespace ApTwoSq
open DetChain LibRing LibMod LibZp LibEulerCrit LibInt

theorem odd_nat (n : Nat) (h : 2 * Int.ofNat n + 1 = 0) : False :=
  have h' : Int.ofNat (2 * n + 1) = Int.ofNat 0 := h
  Nat.noConfusion (Int.ofNat.inj h')

/-- **2y + 1 is not 0.** -/
theorem odd_ne (y : Int) (h : 2 * y + 1 = 0) : False := by
  cases y with
  | ofNat n => exact odd_nat n h
  | negSucc n =>
    have e0 : Int.negSucc n = -(Int.ofNat n + 1) := rfl
    rw [e0] at h
    refine odd_nat n ?_
    have e : 2 * Int.ofNat n + 1 = -(2 * -(Int.ofNat n + 1) + 1) := by
      generalize Int.ofNat n = N
      lib_int
    rw [e, h]
    rfl

theorem cP (m : Nat) : castZ (znR (k m)) (Int.ofNat (k m + 1)) = (znR (k m)).zero := LibFFInst.castN_p_zero m

theorem zmul (m : Nat) (x : Int) : castZ (znR (k m)) (Int.ofNat (k m + 1) * x) = (znR (k m)).zero := by
  rw [LibCastZ.castZ_mul, cP]
  generalize castZ (znR (k m)) x = y
  lib_ring

/-- **If p divides A d - B c then A is one of c, -c, d, -d.** -/
theorem core (m : Nat) (hp : Prime1 (k m)) (A B c d : Int)
    (h1 : A * A + B * B = 4 * Int.ofNat (k m + 1)) (h2 : c * c + d * d = 4 * Int.ofNat (k m + 1))
    (hz : castZ (znR (k m)) (A * d - B * c) = (znR (k m)).zero) : A = c ∨ A = -c ∨ A = d ∨ A = -d := by
  obtain ⟨t, ht⟩ := CastDvd.int_dvd (k m) _ hz
  have hsq : castZ (znR (k m)) ((A * c + B * d) * (A * c + B * d)) = (znR (k m)).zero := by
    have e : (A * c + B * d) * (A * c + B * d) = Int.ofNat (k m + 1) * (16 * Int.ofNat (k m + 1) - Int.ofNat (k m + 1) * (t * t)) := by
      have e2 : (A * c + B * d) * (A * c + B * d)
          = (A * A + B * B) * (c * c + d * d) - (A * d - B * c) * (A * d - B * c) := by lib_int
      rw [e2, h1, h2, ht]
      generalize Int.ofNat (k m + 1) = Q
      lib_int
    rw [e]
    exact zmul m _
  rw [LibCastZ.castZ_mul] at hsq
  have hu0 : castZ (znR (k m)) (A * c + B * d) = (znR (k m)).zero := (zp_noZD (k m) hp _ _ hsq).elim (fun e => e) (fun e => e)
  obtain ⟨s, hs⟩ := CastDvd.int_dvd (k m) _ hu0
  exact TwoSqInt.pin (k m) A B c d s t h1 h2 hs ht

/-- **Two representations of 4p: A is one of c, -c, d, -d.** -/
theorem four (m : Nat) (hp : Prime1 (k m)) (A B c d : Int)
    (h1 : A * A + B * B = 4 * Int.ofNat (k m + 1)) (h2 : c * c + d * d = 4 * Int.ofNat (k m + 1)) :
    A = c ∨ A = -c ∨ A = d ∨ A = -d := by
  have hprod : castZ (znR (k m)) ((A * d - B * c) * (A * d + B * c)) = (znR (k m)).zero := by
    have e : (A * d - B * c) * (A * d + B * c) = Int.ofNat (k m + 1) * (4 * (A * A - c * c)) := by
      have e2 : (A * d - B * c) * (A * d + B * c) = (A * A) * (c * c + d * d) - (A * A + B * B) * (c * c) := by lib_int
      rw [e2, h1, h2]
      generalize Int.ofNat (k m + 1) = Q
      lib_int
    rw [e]
    exact zmul m _
  rw [LibCastZ.castZ_mul] at hprod
  cases zp_noZD (k m) hp _ _ hprod with
  | inl h => exact core m hp A B c d h1 h2 h
  | inr h =>
    have h1' : A * A + -B * -B = 4 * Int.ofNat (k m + 1) := by
      have e : A * A + -B * -B = A * A + B * B := by lib_int
      rw [e]
      exact h1
    have hz' : castZ (znR (k m)) (A * d - -B * c) = (znR (k m)).zero := by
      have e : A * d - -B * c = A * d + B * c := by lib_int
      rw [e]
      exact h
    exact core m hp A (-B) c d h1' h2 hz'

/-- **a_p(E32) = 2a for p = a^2 + b^2, a odd, 2a = p + 1 mod 8.** -/
theorem ap_two_sq (m : Nat) (hp : Prime1 (k m)) (j : Nat) (hm : m + 1 = 2 * j) (a b r q' : Int)
    (hab : a * a + b * b = Int.ofNat (k m + 1)) (ha : a = 2 * r + 1) (hn : 2 * a = Int.ofNat (k m + 1) + 1 + 8 * q') :
    Open.BSDF.ap BB1Stmt.e32 (k m + 1) = 2 * a := by
  obtain ⟨B, hB⟩ := JacTwoSq.two_sq_ap m hp
  rw [ApMod8.leg_m1 m j hm] at hB
  obtain ⟨q, hq⟩ := ApMod8.ap_mod8 m hp j hm
  have eP : Int.ofNat (k m + 1) = 2 * (2 * Int.ofNat j) + 1 := by
    show Int.ofNat (2 * (m + 1) + 1) = 2 * (2 * Int.ofNat j) + 1
    rw [hm]
    rfl
  revert hB hq
  generalize Open.BSDF.ap BB1Stmt.e32 (k m + 1) = A
  intro hB hq
  have h1 : A * A + B * B = 4 * Int.ofNat (k m + 1) := by
    rw [hB]
    generalize Int.ofNat (k m + 1) = Q
    lib_int
  have h2 : (2 * a) * (2 * a) + (2 * b) * (2 * b) = 4 * Int.ofNat (k m + 1) := by
    rw [← hab]
    lib_int
  have hq2 := hq
  have hn2 := hn
  have hab2 := hab
  rw [eP] at hq2 hn2 hab2
  generalize Int.ofNat j = J at hq2 hn2 hab2
  -- b odd is impossible
  have bodd : ∀ E : Int, b = 2 * E + 1 → False := by
    intro E hb
    rw [ha, hb] at hab2
    refine odd_ne (2 * (r * r + r + E * E + E - J)) ?_
    have e : 2 * (2 * (r * r + r + E * E + E - J)) + 1
        = ((2 * r + 1) * (2 * r + 1) + (2 * E + 1) * (2 * E + 1)) - (2 * (2 * J) + 1) := by lib_int
    rw [e, hab2]
    generalize 2 * (2 * J) + 1 = w
    lib_int
  cases four m hp A B (2 * a) (2 * b) h1 h2 with
  | inl h => exact h
  | inr h =>
    cases h with
    | inl h =>
      exfalso
      rw [hq2, hn2] at h
      have z : Int.ofNat (3 + 1) * (2 * (J + q + q') + 1) = 0 := by
        show (4 : Int) * (2 * (J + q + q') + 1) = 0
        have e : (4 : Int) * (2 * (J + q + q') + 1)
            = (2 * (2 * J) + 1 + 1 + 8 * q) - -(2 * (2 * J) + 1 + 1 + 8 * q') := by lib_int
        rw [e, h]
        generalize -(2 * (2 * J) + 1 + 1 + 8 * q') = w
        lib_int
      exact odd_ne _ (TwoSqInt.mul_cancel 3 _ z)
    | inr h =>
      cases h with
      | inl h =>
        exfalso
        have z : Int.ofNat (1 + 1) * (b - (2 * (J + 2 * q) + 1)) = 0 := by
          show (2 : Int) * (b - (2 * (J + 2 * q) + 1)) = 0
          have e : (2 : Int) * (b - (2 * (J + 2 * q) + 1)) = 2 * b - (2 * (2 * J) + 1 + 1 + 8 * q) := by lib_int
          rw [e, ← h, hq2]
          generalize 2 * (2 * J) + 1 + 1 + 8 * q = w
          lib_int
        have hb0 := TwoSqInt.mul_cancel 1 _ z
        refine bodd (J + 2 * q) ?_
        have e : b = (b - (2 * (J + 2 * q) + 1)) + (2 * (J + 2 * q) + 1) := by lib_int
        rw [e, hb0]
        generalize 2 * (J + 2 * q) + 1 = w
        lib_int
      | inr h =>
        exfalso
        have z : Int.ofNat (1 + 1) * (b - (2 * (-(J + 2 * q) - 1) + 1)) = 0 := by
          show (2 : Int) * (b - (2 * (-(J + 2 * q) - 1) + 1)) = 0
          have e : (2 : Int) * (b - (2 * (-(J + 2 * q) - 1) + 1)) = (2 * (2 * J) + 1 + 1 + 8 * q) - -(2 * b) := by lib_int
          rw [e, ← h, hq2]
          generalize 2 * (2 * J) + 1 + 1 + 8 * q = w
          lib_int
        have hb0 := TwoSqInt.mul_cancel 1 _ z
        refine bodd (-(J + 2 * q) - 1) ?_
        have e : b = (b - (2 * (-(J + 2 * q) - 1) + 1)) + (2 * (-(J + 2 * q) - 1) + 1) := by lib_int
        rw [e, hb0]
        generalize 2 * (-(J + 2 * q) - 1) + 1 = w
        lib_int

end ApTwoSq

#print axioms ApTwoSq.odd_nat
#print axioms ApTwoSq.odd_ne
#print axioms ApTwoSq.cP
#print axioms ApTwoSq.zmul
#print axioms ApTwoSq.core
#print axioms ApTwoSq.four
#print axioms ApTwoSq.ap_two_sq
