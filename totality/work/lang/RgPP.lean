/-
  lang/RgPP — T51 / G4 (b1) at all n, (pp3) step (w2): **the element count Rg of lang/RMult11 at a prime power is the
  abstract sequence Rr of lang/PPConv**, with x = 1 at a split prime and x = −1 at an inert prime (p ≠ 11):
    md_pow     11 ∤ P ⇒ 11 ∤ P^i
    par        every i is 2k or 2k + 1
    rg_split   Rg(p^i) = Rr 1 i      (lang/RSplit11.r_split, lang/RrVals.split)
    rg_inert   Rg(p^i) = Rr (−1) i   (lang/RSplit11.r_inert_even / r_inert_odd, lang/RrVals.inert)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.RMult11
import lang.RSplit11
import lang.RrVals

namespace RgPP

open FTAChain DetChain ZMod HeckeMult11 Prim11 RMult11

local notation "𝕆" => Ring11.ring11 LibInt.intR

theorem md_pow (P : Nat) (h : ¬ md 10 P = 0) : ∀ i, ¬ md 10 (P ^ i) = 0
  | 0 => RMult11.sne 0
  | i + 1 => by
    show ¬ md 10 (P ^ i * P) = 0
    rw [md_mul2]
    exact nz11 _ _ (md_lt 10 _) (md_lt 10 P) (md_pow P h i) h

theorem par : ∀ i : Nat, ∃ k, i = 2 * k ∨ i = 2 * k + 1
  | 0 => ⟨0, Or.inl rfl⟩
  | i + 1 =>
    match par i with
    | ⟨k, Or.inl h⟩ => ⟨k, Or.inr (congrArg (· + 1) h)⟩
    | ⟨k, Or.inr h⟩ => ⟨k + 1, Or.inl ((congrArg (· + 1) h).trans rfl)⟩

theorem cw_same (n : Nat) : cw11 one11 n = cw11 RSplit11.one1 n := rfl

theorem rg_split (P : Nat) (hp : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1) (π : Int × Int)
    (hπ : Euc11.nrm π = P + 1 + 1) (pπ : Prim11 π) (h11 : ¬ md 10 (P + 1 + 1) = 0) (i : Nat) :
    Rg ((P + 1 + 1) ^ i) = PPConv.Rr 1 i := by
  rw [rg_ne _ (md_pow _ h11 i), cw_same, RSplit11.r_split P hp π hπ pπ i]
  exact (RrVals.split i).symm

theorem rg_inert (P : Nat) (hpr : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1)
    (hc : ∃ K, Int.ofNat (P + 1 + 1) = 11 * K + 2 ∨ Int.ofNat (P + 1 + 1) = 11 * K + 6 ∨ Int.ofNat (P + 1 + 1) = 11 * K + 7 ∨ Int.ofNat (P + 1 + 1) = 11 * K + 8 ∨ Int.ofNat (P + 1 + 1) = 11 * K + 10)
    (h11 : ¬ md 10 (P + 1 + 1) = 0) (i : Nat) : Rg ((P + 1 + 1) ^ i) = PPConv.Rr (-1) i := by
  rw [rg_ne _ (md_pow _ h11 i), cw_same]
  obtain ⟨k, hk | hk⟩ := par i
  · rw [hk, RSplit11.r_inert_even P hpr hc k, (RrVals.inert k).1] <;> rfl
  · rw [hk, RSplit11.r_inert_odd P hc k, (RrVals.inert k).2] <;> rfl

end RgPP

#print axioms RgPP.md_pow
#print axioms RgPP.par
#print axioms RgPP.cw_same
#print axioms RgPP.rg_split
#print axioms RgPP.rg_inert
