/-
  bsd/ApPrimary.lean — T39 goal BB-1l (the trace of y^2 = x^3 - x is pi + conj pi for the primary Gaussian prime): for
  every prime p = 2m + 3 with p = 1 mod 4 (m + 1 = 2j) there are integers a, b, c, w with
      a^2 + b^2 = p,   b = 2c,   a + b = 1 + 4w,   a_p(E32) = 2a
  (ap_primary). The conditions b even and a + b = 1 mod 4 say that pi = a + b i is primary (pi = 1 mod 2 + 2i), so
  a_p(E32) = pi + conj(pi) for the primary prime pi above p: the Hecke character of Q(i) attached to E32 at the split
  primes. From bsd/ApFermat.fermat_ap (a odd, 2a = p + 1 mod 8): an odd b would make a^2 + b^2 even (b_even), and with
  a = 2r + 1, b = 2c the congruence gives r^2 + c^2 + 2q' = 0, so r and c have the same parity (same_par).
    b_even, same_par   the two parity steps
    ap_primary         the statement
  Lean 4 core plus bsd/ApFermat. Proofs by hand.
-/
import bsd.ApFermat

namespace ApPrimary
open DetChain LibRing LibMod LibZp LibEulerCrit LibInt

/-- **An odd b is impossible: a^2 + b^2 is odd for a odd.** -/
theorem b_even (J r b : Int) (hab : (2 * r + 1) * (2 * r + 1) + b * b = 2 * (2 * J) + 1) : ∃ c : Int, b = 2 * c := by
  obtain ⟨c, hc⟩ := ApFermat.int_parity b
  cases hc with
  | inl h => exact ⟨c, h⟩
  | inr h =>
    exfalso
    rw [h] at hab
    refine ApTwoSq.odd_ne (2 * J - (2 * (r * r) + 2 * r + 2 * (c * c) + 2 * c + 1)) ?_
    have e : 2 * (2 * J - (2 * (r * r) + 2 * r + 2 * (c * c) + 2 * c + 1)) + 1
        = (2 * (2 * J) + 1) - ((2 * r + 1) * (2 * r + 1) + (2 * c + 1) * (2 * c + 1)) := by lib_int
    rw [e, ← hab]
    generalize (2 * r + 1) * (2 * r + 1) + (2 * c + 1) * (2 * c + 1) = w
    lib_int

/-- **r^2 + c^2 + 2q = 0 forces r + c even: 2r + 1 + 2c = 1 + 4w.** -/
theorem same_par (r c q : Int) (h : r * r + c * c + 2 * q = 0) : ∃ w : Int, 2 * r + 1 + 2 * c = 1 + 4 * w := by
  obtain ⟨r1, hr⟩ := ApFermat.int_parity r
  obtain ⟨c1, hc⟩ := ApFermat.int_parity c
  cases hr with
  | inl hr =>
    cases hc with
    | inl hc =>
      refine ⟨r1 + c1, ?_⟩
      rw [hr, hc]
      lib_int
    | inr hc =>
      exfalso
      rw [hr, hc] at h
      refine ApTwoSq.odd_ne (2 * (r1 * r1) + 2 * (c1 * c1) + 2 * c1 + q) ?_
      have e : 2 * (2 * (r1 * r1) + 2 * (c1 * c1) + 2 * c1 + q) + 1
          = 2 * r1 * (2 * r1) + (2 * c1 + 1) * (2 * c1 + 1) + 2 * q := by lib_int
      rw [e, h]
  | inr hr =>
    cases hc with
    | inl hc =>
      exfalso
      rw [hr, hc] at h
      refine ApTwoSq.odd_ne (2 * (r1 * r1) + 2 * r1 + 2 * (c1 * c1) + q) ?_
      have e : 2 * (2 * (r1 * r1) + 2 * r1 + 2 * (c1 * c1) + q) + 1
          = (2 * r1 + 1) * (2 * r1 + 1) + 2 * c1 * (2 * c1) + 2 * q := by lib_int
      rw [e, h]
    | inr hc =>
      refine ⟨r1 + c1 + 1, ?_⟩
      rw [hr, hc]
      lib_int

/-- **a_p(E32) = pi + conj(pi) for the primary prime pi = a + b i above p = 1 mod 4.** -/
theorem ap_primary (m : Nat) (hp : Prime1 (k m)) (j : Nat) (hm : m + 1 = 2 * j) :
    ∃ a b c w : Int, a * a + b * b = Int.ofNat (k m + 1) ∧ b = 2 * c ∧ a + b = 1 + 4 * w ∧
      Open.BSDF.ap BB1Stmt.e32 (k m + 1) = 2 * a := by
  obtain ⟨a, b, r, q', hab, ha, hn, hap⟩ := ApFermat.fermat_ap m hp j hm
  have eP : Int.ofNat (k m + 1) = 2 * (2 * Int.ofNat j) + 1 := by
    show Int.ofNat (2 * (m + 1) + 1) = 2 * (2 * Int.ofNat j) + 1
    rw [hm]
    rfl
  have hab2 := hab
  have hn2 := hn
  rw [eP] at hab2 hn2
  generalize Int.ofNat j = J at hab2 hn2
  rw [ha] at hab2 hn2
  obtain ⟨c, hc⟩ := b_even J r b hab2
  rw [hc] at hab2
  have z : Int.ofNat (3 + 1) * (r * r + c * c + 2 * q') = 0 := by
    show (4 : Int) * (r * r + c * c + 2 * q') = 0
    have e : (4 : Int) * (r * r + c * c + 2 * q')
        = ((2 * r + 1) * (2 * r + 1) + 2 * c * (2 * c) + 1 + 8 * q') - 2 * (2 * r + 1) := by lib_int
    rw [e, hab2, hn2]
    generalize 2 * (2 * J) + 1 + 1 + 8 * q' = w
    lib_int
  obtain ⟨w, hw⟩ := same_par r c q' (TwoSqInt.mul_cancel 3 _ z)
  refine ⟨a, b, c, w, hab, hc, ?_, hap⟩
  rw [ha, hc]
  exact hw

end ApPrimary

#print axioms ApPrimary.b_even
#print axioms ApPrimary.same_par
#print axioms ApPrimary.ap_primary
