/-
  lang/SWAll — T51 / G4 at all n: **a(n) ≡ σ(n) (mod 5) for every n ≥ 1 with 11 ∤ n, a(n) = [qⁿ] η(z)²η(11z)²**,
  on the modular-form side.  Odd n is lang/SWOdd (Siegel–Weil + E1a).  For n = 2^k o, o odd: the T₂ relations
  (lang/Iso11T2z: a(2o) = −2 a(o), a(4m) + 2 a(m) = −2 a(2m)) give a(2^k o) = c_k a(o) with
  c_{k+2} = −2 c_{k+1} − 2 c_k, and σ(2^k o) = s_k σ(o) (SigmaMult.sig_mult, SigPP.sig_pp) with
  s_{k+2} = 3 s_{k+1} − 2 s_k; the two recursions agree mod 5, so c_k ≡ s_k (mod 5).
  Lean 4 core only, proofs by hand (lib_int, lib_nat), no axioms.
-/
import lang.SWOdd
import lang.SigPP
import lang.MultExt
import lang.StrongMult1
import lib.Semi
import lib.IntRing

namespace SWAll

open ZMod (md md_zero_dv dv_md_zero)
open Iso11T2z (a)

/-- the T₂ multipliers: c_0 = 1, c_1 = a₂ = −2, c_{k+2} = −2 c_{k+1} − 2 c_k. -/
def c : Nat → Int
  | 0 => 1
  | 1 => -2
  | k + 2 => -2 * c (k + 1) - 2 * c k

/-- σ(2^k). -/
def s (k : Nat) : Int := PPConv.sg 2 k

theorem pow_one_mul (n : Nat) : 2 ^ 0 * n = n := by
  show 1 * n = n
  lib_nat

theorem pow_succ_mul (k n : Nat) : 2 ^ (k + 1) * n = 2 * (2 ^ k * n) := by
  show (2 ^ k * 2) * n = 2 * (2 ^ k * n)
  generalize 2 ^ k = x
  lib_nat

/-- **a(2^k o) = c_k a(o) for odd o.** -/
theorem a_two (m : Nat) : ∀ k, a (2 ^ k * (2 * m + 1)) = c k * a (2 * m + 1) ∧
    a (2 ^ (k + 1) * (2 * m + 1)) = c (k + 1) * a (2 * m + 1)
  | 0 => by
    refine ⟨?_, ?_⟩
    · rw [pow_one_mul]
      show a (2 * m + 1) = 1 * a (2 * m + 1)
      lib_int
    · rw [pow_succ_mul, pow_one_mul]
      exact Iso11T2z.t2_odd m
  | k + 1 => by
    obtain ⟨h0, h1⟩ := a_two m k
    refine ⟨h1, ?_⟩
    have t := Iso11T2z.t2_even (2 ^ k * (2 * m + 1))
    rw [← pow_succ_mul, ← pow_succ_mul, h0, h1] at t
    show a (2 ^ (k + 1 + 1) * (2 * m + 1)) = (-2 * c (k + 1) - 2 * c k) * a (2 * m + 1)
    generalize a (2 ^ (k + 1 + 1) * (2 * m + 1)) = x at t ⊢
    generalize a (2 * m + 1) = y at t ⊢
    calc x = (x + 2 * (c k * y)) - 2 * (c k * y) := by lib_int
      _ = -2 * (c (k + 1) * y) - 2 * (c k * y) := by rw [t]
      _ = (-2 * c (k + 1) - 2 * c k) * y := by lib_int

theorem s_succ (k : Nat) : s (k + 1) = s k + 2 * PPConv.pw 2 k := rfl

theorem s_rec (k : Nat) : s (k + 2) = 3 * s (k + 1) - 2 * s k := by
  show s (k + 1 + 1) = 3 * s (k + 1) - 2 * s k
  rw [s_succ (k + 1), s_succ k]
  show s k + 2 * PPConv.pw 2 k + 2 * (2 * PPConv.pw 2 k) = 3 * (s k + 2 * PPConv.pw 2 k) - 2 * s k
  generalize s k = u
  generalize PPConv.pw 2 k = p
  lib_int

/-- **c_k ≡ σ(2^k) (mod 5).** -/
theorem cs_five : ∀ k, (∃ e, c k - s k = 5 * e) ∧ (∃ e, c (k + 1) - s (k + 1) = 5 * e)
  | 0 => ⟨⟨0, rfl⟩, ⟨-1, rfl⟩⟩
  | k + 1 => by
    obtain ⟨⟨e0, h0⟩, ⟨e1, h1⟩⟩ := cs_five k
    refine ⟨⟨e1, h1⟩, ⟨-2 * e1 - 2 * e0 - s (k + 1), ?_⟩⟩
    show (-2 * c (k + 1) - 2 * c k) - s (k + 2) = _
    rw [s_rec k]
    have h0' : c k = s k + 5 * e0 := by rw [← h0]; lib_int
    have h1' : c (k + 1) = s (k + 1) + 5 * e1 := by rw [← h1]; lib_int
    rw [h0', h1']
    generalize s k = u
    generalize s (k + 1) = v
    lib_int

theorem odd_not_dv2 (m : Nat) (h : FTAChain.Dv (0 + 1 + 1) (2 * m + 1)) : False := by
  obtain ⟨q, e⟩ := h
  apply Iso11T2z.odd_ne2 (Int.ofNat q) m
  rw [e]
  show 2 * Int.ofNat q = Int.ofNat q * 2
  lib_int

/-- **σ(2^k o) = σ(2^k) σ(o) for odd o.** -/
theorem sig_two (k m : Nat) : SigmaMult.sig (2 ^ k * (2 * m + 1)) = s k * SigmaMult.sig (2 * m + 1) := by
  have h := SigmaMult.sig_mult ((0 + 1 + 1) ^ k) (2 * m + 1) (MultExt.pow_pos 0 k) (Nat.zero_lt_succ _)
    (MultExt.cop_ppow 0 k (2 * m + 1) StrongMult1.two_prime (odd_not_dv2 m))
  rw [SigPP.sig_pp 0 k StrongMult1.two_prime] at h
  exact h

theorem h11_odd (k m : Nat) (h11 : ¬ md 10 (2 ^ k * (2 * m + 1)) = 0) : ¬ md 10 (2 * m + 1) = 0 := fun h => by
  obtain ⟨T, hT⟩ := md_zero_dv 10 _ h
  apply h11
  apply dv_md_zero 10
  refine ⟨2 ^ k * T, ?_⟩
  rw [hT]
  generalize 2 ^ k = x
  lib_nat

/-- **a(2^k o) ≡ σ(2^k o) (mod 5) for odd o, 11 ∤ 2^k o.** -/
theorem cong_two (k m : Nat) (h11 : ¬ md 10 (2 ^ k * (2 * m + 1)) = 0) :
    ∃ e, a (2 ^ k * (2 * m + 1)) - SigmaMult.sig (2 ^ k * (2 * m + 1)) = 5 * e := by
  have ho := SWOdd.cong_odd m (h11_odd k m h11)
  obtain ⟨⟨e, he⟩, _⟩ := cs_five k
  rw [(a_two m k).1, sig_two k m]
  have hc : c k = s k + 5 * e := by rw [← he]; lib_int
  rw [hc]
  generalize a (2 * m + 1) = x at ho ⊢
  generalize SigmaMult.sig (2 * m + 1) = y at ho ⊢
  refine ⟨e * x + s k * (5 * (x - y) + 2 * Iso11T2z.SA (2 * m + 1)), ?_⟩
  calc (s k + 5 * e) * x - s k * y = 5 * (e * x) + s k * (x - y) := by lib_int
    _ = 5 * (e * x) + s k * (5 * (5 * (x - y) + 2 * Iso11T2z.SA (2 * m + 1))) := by rw [← ho]
    _ = 5 * (e * x + s k * (5 * (x - y) + 2 * Iso11T2z.SA (2 * m + 1))) := by
      generalize Iso11T2z.SA (2 * m + 1) = z
      lib_int

theorem parity : ∀ n : Nat, ∃ j, n = 2 * j ∨ n = 2 * j + 1
  | 0 => ⟨0, Or.inl rfl⟩
  | n + 1 => by
    obtain ⟨j, hj⟩ := parity n
    cases hj with
    | inl h => exact ⟨j, Or.inr (by rw [h])⟩
    | inr h => exact ⟨j + 1, Or.inl (by rw [h]; lib_nat)⟩

/-- **every n ≥ 1 is 2^k (2m + 1).** -/
theorem two_odd : ∀ F n : Nat, n + 1 ≤ F → ∃ k m, n + 1 = 2 ^ k * (2 * m + 1)
  | 0, _, h => absurd h (Nat.not_succ_le_zero _)
  | F + 1, n, h => by
    obtain ⟨j, hj⟩ := parity (n + 1)
    cases hj with
    | inr h1 => exact ⟨0, j, by rw [pow_one_mul]; exact h1⟩
    | inl h2 =>
      cases j with
      | zero => exact Nat.noConfusion h2
      | succ j' =>
        have hle : j' + 1 ≤ F := by
          have a1 : n + 1 = (j' + 1) + (j' + 1) := by rw [h2]; lib_nat
          rw [a1] at h
          have a2 : (j' + 1) + j' + 1 ≤ F + 1 := Nat.le_trans (Nat.le_of_eq (by lib_nat)) h
          exact Nat.le_trans (Nat.le_add_right (j' + 1) j') (Nat.le_of_succ_le_succ a2)
        obtain ⟨k, m, hkm⟩ := two_odd F j' hle
        refine ⟨k + 1, m, ?_⟩
        rw [pow_succ_mul, ← hkm, h2]

/-- **a(n) ≡ σ(n) (mod 5) for every n ≥ 1, 11 ∤ n, with a(n) = [qⁿ] η(z)²η(11z)².** -/
theorem cong_all (n : Nat) (h11 : ¬ md 10 (n + 1) = 0) : ∃ e, a (n + 1) - SigmaMult.sig (n + 1) = 5 * e := by
  obtain ⟨k, m, hkm⟩ := two_odd (n + 1) n (Nat.le_refl _)
  rw [hkm] at h11 ⊢
  exact cong_two k m h11

end SWAll

#print axioms SWAll.c
#print axioms SWAll.s
#print axioms SWAll.pow_one_mul
#print axioms SWAll.pow_succ_mul
#print axioms SWAll.a_two
#print axioms SWAll.s_succ
#print axioms SWAll.s_rec
#print axioms SWAll.cs_five
#print axioms SWAll.odd_not_dv2
#print axioms SWAll.sig_two
#print axioms SWAll.h11_odd
#print axioms SWAll.cong_two
#print axioms SWAll.parity
#print axioms SWAll.two_odd
#print axioms SWAll.cong_all
