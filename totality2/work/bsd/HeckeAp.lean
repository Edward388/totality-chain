/-
  bsd/HeckeAp.lean — T39 goal BB-1q-5b-5b-5 (the Hecke coefficient equals a_p(E32) at every odd prime): with the
  Hecke coefficient c(n) of bsd/HeckeCoef (the sum of the primary Gaussian integers of norm n),
      c(p) = (a_p(E32), 0)   at every prime p = 1 (mod 4)                        (hc_ap_split)
      c(p) = (a_p(E32), 0)   at every prime p = 3 (mod 4)                        (hc_ap_inert)
  The split case joins bsd/HeckeSplit.hc_split (c(p) = pi + conj pi) with bsd/EulerMatch.split_factor (a primary pi
  of norm p with pi + conj pi = a_p); the inert case joins bsd/HeckeInert.hc_inert with bsd/BB1c.ap32_inert.
    self_mul       x * y = x with x > 0 gives y = 1
    prime_nat      the divisor form of a prime gives the factor form used by bsd/GaussNormP
    one_lt         1 < 2 (m + 1) + 1
    hc_ap_split, hc_ap_inert   the statements
  Lean 4 core plus bsd/HeckeSplit, bsd/HeckeInert, bsd/EulerMatch. Proofs by hand.
-/
import bsd.HeckeSplit
import bsd.HeckeInert
import bsd.EulerMatch

namespace HeckeAp
open Open.BSDF DetChain LibRing LibSum LibSemi LibMod LibZp LibEulerCrit LibLeg LibLegSum LibSqrt CntFold CntZN BB1Stmt LibInt

/-- x * y = x with x > 0 gives y = 1. -/
theorem self_mul (x y : Nat) (hx : 0 < x) (h : x * y = x) : y = 1 := by
  cases y with
  | zero =>
    have e : x = 0 := h.symm.trans (Nat.mul_zero x)
    rw [e] at hx
    exact absurd hx (Nat.lt_irrefl 0)
  | succ y =>
    cases y with
    | zero => rfl
    | succ y =>
      have e : x * (y + 1 + 1) = x * y + (x + x) := by lib_nat
      rw [e] at h
      have h2 : x + x ≤ x := by
        have h3 := Nat.le_add_left (x + x) (x * y)
        rw [h] at h3
        exact h3
      exact absurd (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hx) h2) (Nat.lt_irrefl x)

/-- **The divisor form of a prime gives the factor form.** -/
theorem prime_nat (m : Nat) (hp : Prime1 (k m)) : ∀ x y : Nat, x * y = k m + 1 → x = 1 ∨ y = 1 :=
  fun x y h => match hp x ⟨y, h.symm⟩ with
    | Or.inl e => Or.inl e
    | Or.inr e => Or.inr (self_mul x y (by rw [e]; exact Nat.zero_lt_succ _) (h.trans e.symm))

theorem one_lt (m : Nat) : 1 < k m + 1 := by
  show 1 < 2 * (m + 1) + 1
  rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by lib_nat]
  exact Nat.succ_lt_succ (Nat.zero_lt_succ _)

/-- **At a prime p = 1 (mod 4) the Hecke coefficient is (a_p(E32), 0).** -/
theorem hc_ap_split (m : Nat) (hp : Prime1 (k m)) (j : Nat) (hm : m + 1 = 2 * j) :
    HeckeCoef.hc (k m + 1) = (Open.BSDF.ap BB1Stmt.e32 (k m + 1), 0) := by
  obtain ⟨⟨a, b⟩, ⟨c, w, hb, hw⟩, hn, htr⟩ := EulerMatch.split_factor m hp j hm
  have h0 : a * a + b * b = Int.ofNat (k m + 1) :=
    congrArg Prod.fst ((EulerMatch.norm_real a b).symm.trans hn)
  have nN : GaussBox.normN (a, b) = k m + 1 := Int.ofNat.inj ((GaussBox.norm_eq (a, b)).symm.trans h0)
  exact (HeckeSplit.hc_split (k m + 1) (prime_nat m hp) (one_lt m) (a, b) ⟨c, w, hb, hw⟩ nN).trans htr

/-- **At a prime p = 3 (mod 4) the Hecke coefficient is (a_p(E32), 0) = (0, 0).** -/
theorem hc_ap_inert (p : Nat) (hp : Prime p) (h4 : p % 4 = 3) :
    HeckeCoef.hc p = (Open.BSDF.ap BB1Stmt.e32 p, 0) := by
  rw [BB1c.ap32_inert p hp h4]
  have hf := BB1c.p_form p h4
  generalize dv 4 p = q at hf
  rw [hf]
  exact HeckeInert.hc_inert q

end HeckeAp

#print axioms HeckeAp.self_mul
#print axioms HeckeAp.prime_nat
#print axioms HeckeAp.one_lt
#print axioms HeckeAp.hc_ap_split
#print axioms HeckeAp.hc_ap_inert
