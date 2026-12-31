/-
  bsd/ApFermat.lean — T39 goal BB-1k (two squares from the trace of y^2 = x^3 - x): for every prime p = 2m + 3 with
  p = 1 mod 4 (m + 1 = 2j) the trace A = a_p(E32) is twice an odd integer a, and there is an integer b with
      a^2 + b^2 = p,   a = 2r + 1,   2a = p + 1 + 8 q',   a_p(E32) = 2a
  (fermat_ap). So the two-square representation of p assumed in bsd/ApTwoSq.ap_two_sq always exists, and is given by
  the trace itself: A = p + 1 mod 8 (bsd/ApMod8.ap_mod8) makes A = 2a with a odd, A^2 + B^2 = 4p
  (bsd/JacTwoSq.two_sq_ap) then forces B even (an odd B gives an odd number equal to 0), B = 2b, and
  4 (a^2 + b^2 - p) = 0.
    int_parity     every integer is 2b or 2b + 1
    fermat_ap      the statement
  Lean 4 core plus bsd/ApTwoSq, bsd/TorsionImage. Proofs by hand.
-/
import bsd.ApTwoSq
import bsd.TorsionImage

namespace ApFermat
open DetChain LibRing LibMod LibZp LibEulerCrit LibInt

/-- **Every integer is 2b or 2b + 1.** -/
theorem int_parity (B : Int) : ∃ b : Int, B = 2 * b ∨ B = 2 * b + 1 := by
  cases B with
  | ofNat n =>
    obtain ⟨c, hc⟩ := TorsionImage.parity n
    cases hc with
    | inl h => exact ⟨Int.ofNat c, Or.inl (by rw [h]; rfl)⟩
    | inr h => exact ⟨Int.ofNat c, Or.inr (by rw [h]; rfl)⟩
  | negSucc n =>
    have e0 : Int.negSucc n = -(Int.ofNat n + 1) := rfl
    obtain ⟨c, hc⟩ := TorsionImage.parity n
    cases hc with
    | inl h =>
      refine ⟨-(Int.ofNat c) - 1, Or.inr ?_⟩
      rw [e0, h]
      show -(2 * Int.ofNat c + 1) = 2 * (-(Int.ofNat c) - 1) + 1
      generalize Int.ofNat c = C
      lib_int
    | inr h =>
      refine ⟨-(Int.ofNat c) - 1, Or.inl ?_⟩
      rw [e0, h]
      show -((2 * Int.ofNat c + 1) + 1) = 2 * (-(Int.ofNat c) - 1)
      generalize Int.ofNat c = C
      lib_int

/-- **p = a^2 + b^2 with a_p(E32) = 2a, a odd, 2a = p + 1 mod 8, at every prime p = 1 mod 4.** -/
theorem fermat_ap (m : Nat) (hp : Prime1 (k m)) (j : Nat) (hm : m + 1 = 2 * j) :
    ∃ a b r q' : Int, a * a + b * b = Int.ofNat (k m + 1) ∧ a = 2 * r + 1 ∧ 2 * a = Int.ofNat (k m + 1) + 1 + 8 * q' ∧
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
  rw [eP]
  generalize Int.ofNat j = J
  intro hB hq
  have hA : A = 2 * (2 * (J + 2 * q) + 1) := by
    rw [hq]
    lib_int
  obtain ⟨b, hb⟩ := int_parity B
  cases hb with
  | inr h =>
    exfalso
    rw [hA, h] at hB
    refine ApTwoSq.odd_ne (2 * ((2 * (J + 2 * q) + 1) * (2 * (J + 2 * q) + 1) + b * b + b - (2 * (2 * J) + 1))) ?_
    have e : 2 * (2 * ((2 * (J + 2 * q) + 1) * (2 * (J + 2 * q) + 1) + b * b + b - (2 * (2 * J) + 1))) + 1
        = (2 * (2 * (J + 2 * q) + 1) * (2 * (2 * (J + 2 * q) + 1)) + (2 * b + 1) * (2 * b + 1))
          - 2 * ((2 * (2 * J) + 1) * (1 + 1)) := by lib_int
    rw [e, hB]
    generalize 2 * ((2 * (2 * J) + 1) * (1 + 1)) = w
    lib_int
  | inl h =>
    refine ⟨2 * (J + 2 * q) + 1, b, J + 2 * q, q, ?_, rfl, ?_, hA⟩
    · rw [hA, h] at hB
      have z : Int.ofNat (3 + 1) * (((2 * (J + 2 * q) + 1) * (2 * (J + 2 * q) + 1) + b * b) - (2 * (2 * J) + 1)) = 0 := by
        show (4 : Int) * (((2 * (J + 2 * q) + 1) * (2 * (J + 2 * q) + 1) + b * b) - (2 * (2 * J) + 1)) = 0
        have e : (4 : Int) * (((2 * (J + 2 * q) + 1) * (2 * (J + 2 * q) + 1) + b * b) - (2 * (2 * J) + 1))
            = (2 * (2 * (J + 2 * q) + 1) * (2 * (2 * (J + 2 * q) + 1)) + 2 * b * (2 * b))
              - 2 * ((2 * (2 * J) + 1) * (1 + 1)) := by lib_int
        rw [e, hB]
        generalize 2 * ((2 * (2 * J) + 1) * (1 + 1)) = w
        lib_int
      have z0 := TwoSqInt.mul_cancel 3 _ z
      have e : (2 * (J + 2 * q) + 1) * (2 * (J + 2 * q) + 1) + b * b
          = (((2 * (J + 2 * q) + 1) * (2 * (J + 2 * q) + 1) + b * b) - (2 * (2 * J) + 1)) + (2 * (2 * J) + 1) := by lib_int
      rw [e, z0]
      generalize 2 * (2 * J) + 1 = w
      lib_int
    · lib_int

end ApFermat

#print axioms ApFermat.int_parity
#print axioms ApFermat.fermat_ap
