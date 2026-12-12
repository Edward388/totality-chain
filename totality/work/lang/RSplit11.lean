/-
  lang/RSplit11 — T51 / G4 (b1) at all n, sw1b (iv) split case: the number of primary elements of ℤ[θ], θ = (1 + √−11)/2,
  of norm p^k is k + 1 when p = N π splits (π primary), and [k even] when p is inert (p a non-square mod 11):
    cw11 (fun _ => 1) (p^k) = k + 1,   cw11 (fun _ => 1) (p^(2k)) = 1,   cw11 (fun _ => 1) (p^(2k+1)) = 0.
  Read off from lang/HeckePrime11.cw3_pk' and lang/Inert11 with the trivial weight.
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.HeckePrime11
import lang.Inert11

namespace RSplit11

open FTAChain DetChain LibInt Frobenius Euc11 Prim11 HeckeMult11

local notation "𝕆" => Ring11.ring11 LibInt.intR

def one1 (_ : Int × Int) : Int × Int := (𝕆).one

theorem one1_mul (α β : Int × Int) : one1 ((𝕆).mul α β) = (𝕆).mul (one1 α) (one1 β) := by
  show (𝕆).one = (𝕆).mul (𝕆).one (𝕆).one
  lib_ring

theorem pw_one : ∀ k, pw (𝕆) (𝕆).one k = (𝕆).one
  | 0 => rfl
  | k + 1 => by
    show (𝕆).mul (pw (𝕆) (𝕆).one k) (𝕆).one = (𝕆).one
    rw [pw_one k]
    lib_ring

theorem Tg_one : ∀ k, HeckePrime.Tg (𝕆) (𝕆).one (𝕆).one k = (Int.ofNat (k + 1), 0)
  | 0 => rfl
  | k + 1 => by
    rw [HeckePrime.Tg_succ, Tg_one k, pw_one]
    rw [show (𝕆).mul (𝕆).one (Int.ofNat (k + 1), (0 : Int)) = (Int.ofNat (k + 1), (0 : Int)) by lib_ring]
    apply Prod.ext
    · show Int.ofNat (k + 1) + 1 = Int.ofNat (k + 1 + 1)
      rfl
    · show (0 : Int) + 0 = 0
      rfl

/-- **R(p^k) = k + 1 at a split prime.** -/
theorem r_split (P : Nat) (hp : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1) (π : Int × Int) (hπ : nrm π = P + 1 + 1)
    (pπ : Prim11 π) (k : Nat) : cw11 one1 ((P + 1 + 1) ^ k) = (Int.ofNat (k + 1), 0) := by
  rw [HeckePrime11.cw3_pk' P one1 one1_mul rfl hp π hπ pπ k]
  exact Tg_one k

/-- **R(p^(2k)) = 1 at an inert prime.** -/
theorem r_inert_even (P : Nat) (hpr : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1)
    (hc : ∃ K, Int.ofNat (P + 1 + 1) = 11 * K + 2 ∨ Int.ofNat (P + 1 + 1) = 11 * K + 6 ∨ Int.ofNat (P + 1 + 1) = 11 * K + 7 ∨ Int.ofNat (P + 1 + 1) = 11 * K + 8 ∨ Int.ofNat (P + 1 + 1) = 11 * K + 10)
    (k : Nat) : cw11 one1 ((P + 1 + 1) ^ (2 * k)) = (𝕆).one :=
  Inert11.cw11_even P one1 hpr hc k

/-- **R(p^(2k+1)) = 0 at an inert prime.** -/
theorem r_inert_odd (P : Nat)
    (hc : ∃ K, Int.ofNat (P + 1 + 1) = 11 * K + 2 ∨ Int.ofNat (P + 1 + 1) = 11 * K + 6 ∨ Int.ofNat (P + 1 + 1) = 11 * K + 7 ∨ Int.ofNat (P + 1 + 1) = 11 * K + 8 ∨ Int.ofNat (P + 1 + 1) = 11 * K + 10)
    (k : Nat) : cw11 one1 ((P + 1 + 1) ^ (2 * k + 1)) = (𝕆).zero :=
  Inert11.cw11_odd P one1 hc k

end RSplit11

#print axioms RSplit11.one1
#print axioms RSplit11.one1_mul
#print axioms RSplit11.pw_one
#print axioms RSplit11.Tg_one
#print axioms RSplit11.r_split
#print axioms RSplit11.r_inert_even
#print axioms RSplit11.r_inert_odd
