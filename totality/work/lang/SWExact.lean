/-
  lang/SWExact — T51 / G4: **the exact form of the mod-5 congruence at odd n**: for odd n with 11 ∤ n there is q ∈ ℕ with
    r_A(n) = 12 q   and   σ(n) − a(n) = 5 q,      a(n) = [qⁿ] η(z)²η(11z)²,
  so a(n) = σ(n) − 5 r_A(n)/12 and in particular a(n) ≤ σ(n).  From SWOdd.exact_odd (12 (a − σ) = −5 r_A) and
  r_A(n) ∈ ℕ (a count).
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import lang.SWOdd
import lang.HeckeInert
import lib.IntRing

namespace SWExact

open BijCount (P4 ZZ)
open YMChain (sumK)
open ZMod (md)
open FiniteRecChain (ite_pos' ite_neg')
open Iso11E1a (RA)
open Iso11T2z (SA a)

/-- **a theta count is a natural number.** -/
theorem ra_nat (k : Nat) : ∀ l : List P4, ∃ n : Nat, sumK ZZ (RA k) l = Int.ofNat n
  | [] => ⟨0, rfl⟩
  | v :: vs => by
    obtain ⟨n, hn⟩ := ra_nat k vs
    show ∃ N : Nat, ZZ.add (RA k v) (sumK ZZ (RA k) vs) = Int.ofNat N
    rw [hn]
    unfold RA
    by_cases h : Iso11T2h.qA4 v = Int.ofNat k
    · rw [ite_pos' _ _ h]
      exact ⟨1 + n, rfl⟩
    · rw [ite_neg' _ _ h]
      exact ⟨0 + n, rfl⟩

theorem sa_nat (k : Nat) : ∃ n : Nat, SA k = Int.ofNat n := ra_nat k _

/-- 12 w = a natural number ⇒ w is a natural number. -/
theorem nat_of_twelve (w : Int) (N : Nat) (h : 12 * w = Int.ofNat N) : ∃ q : Nat, w = Int.ofNat q := by
  cases w with
  | ofNat q => exact ⟨q, rfl⟩
  | negSucc m => exact Int.noConfusion h

/-- **r_A(n) = 12 q and σ(n) − a(n) = 5 q, q ∈ ℕ (odd n, 11 ∤ n).** -/
theorem exact_nat (m : Nat) (h11 : ¬ md 10 (2 * m + 1) = 0) :
    ∃ q : Nat, SA (2 * m + 1) = 12 * Int.ofNat q ∧
      SigmaMult.sig (2 * m + 1) - a (2 * m + 1) = 5 * Int.ofNat q := by
  have e := SWOdd.exact_odd m h11
  obtain ⟨N, hN⟩ := sa_nat (2 * m + 1)
  generalize SA (2 * m + 1) = r at e hN ⊢
  generalize a (2 * m + 1) = x at e ⊢
  generalize SigmaMult.sig (2 * m + 1) = y at e ⊢
  have hw : r = 12 * (5 * (y - x) - 2 * r) :=
    calc r = 25 * r - 24 * r := by lib_int
      _ = -5 * (-5 * r) - 24 * r := by lib_int
      _ = -5 * (12 * (x - y)) - 24 * r := by rw [e]
      _ = 12 * (5 * (y - x) - 2 * r) := by lib_int
  obtain ⟨q, hq⟩ := nat_of_twelve (5 * (y - x) - 2 * r) N (hw.symm.trans hN)
  refine ⟨q, hw.trans (by rw [hq]), ?_⟩
  have h1 : 12 * (y - x) = 12 * (5 * Int.ofNat q) := by
    calc 12 * (y - x) = -(12 * (x - y)) := by lib_int
      _ = -(-5 * r) := by rw [e]
      _ = 5 * r := by lib_int
      _ = 5 * (12 * (5 * (y - x) - 2 * r)) := by rw [← hw]
      _ = 12 * (5 * Int.ofNat q) := by rw [hq]; lib_int
  apply HeckeInert.int_cancel' _ _ 11
  calc (y - x) * (12 : Int) = 12 * (y - x) := by lib_int
    _ = 12 * (5 * Int.ofNat q) := h1
    _ = 5 * Int.ofNat q * (12 : Int) := by lib_int

end SWExact

#print axioms SWExact.ra_nat
#print axioms SWExact.sa_nat
#print axioms SWExact.nat_of_twelve
#print axioms SWExact.exact_nat
