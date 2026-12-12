/-
  lang/Coprime2 — T51 / G4 (b1) at all n, (sw4) value-2n uniqueness tool: **if x A + u y = 2 in O = ℤ[θ] and
  N x + N u = 2 m with m odd, then x and u are coprime: x a + u b = 1 for some a, b**.
  The gcd d of x and u (Euc11.egcd_exists) divides 2, so N d · N e = 4: N d = 1 (d = ±1), N d = 2 is impossible
  (NormSmall.no_two), and N d = 4 makes N x + N u divisible by 4, i.e. m even.
    four_cases   a b = 4 in ℕ ⇒ a = 1 ∨ a = 2 ∨ b = 1
    coprime2
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.Euc11
import lang.Unit11
import lang.NormSmall
import lang.GaussInt
import lib.RingTac
import lib.IntRing

namespace Coprime2

open Euc11 (en nrm)

local notation "𝕆" => Ring11.ring11 LibInt.intR

theorem five_le (a b : Nat) : 4 + 1 ≤ ((a + 3) * b + (a + 3)) + (a + 3) :=
  Nat.le_trans (show 4 + 1 ≤ 3 + 3 from Nat.le_succ 5)
    (Nat.le_trans (Nat.add_le_add (Nat.le_add_left 3 a) (Nat.le_add_left 3 a))
      (Nat.add_le_add_right (Nat.le_add_left (a + 3) ((a + 3) * b)) (a + 3)))

theorem four_cases : ∀ a b : Nat, a * b = 4 → a = 1 ∨ a = 2 ∨ b = 1
  | 0, b, h => by rw [Nat.zero_mul] at h; exact Nat.noConfusion h
  | 1, _, _ => Or.inl rfl
  | 2, _, _ => Or.inr (Or.inl rfl)
  | _ + 3, 0, h => Nat.noConfusion h
  | _ + 3, 1, _ => Or.inr (Or.inr rfl)
  | a + 3, b + 2, h => absurd (NormSmall.lt_ne h.symm (five_le a b)) (fun f => f)

theorem en_two : en ((2, 0) : Int × Int) = 4 := rfl

theorem coprime2 (x u A y : Int × Int) (m k : Int)
    (hb : (𝕆).add ((𝕆).mul x A) ((𝕆).mul u y) = (2, 0))
    (hn : en x + en u = 2 * m) (hodd : m = 2 * k + 1) :
    ∃ a b : Int × Int, (𝕆).add ((𝕆).mul x a) ((𝕆).mul u b) = (𝕆).one :=
  match Euc11.egcd_exists (nrm u) x u (Nat.le_refl _) with
  | ⟨d, X, Y, hd, ⟨x', hx⟩, ⟨u', hu⟩⟩ => by
    have he : (𝕆).mul d ((𝕆).add ((𝕆).mul x' A) ((𝕆).mul u' y)) = (2, 0) := by
      rw [← hb, hx, hu]
      lib_ring
    have n4 := congrArg en he
    rw [Euc11.en_mul, en_two, ← Euc11.nrm_cast d, ← Euc11.nrm_cast ((𝕆).add ((𝕆).mul x' A) ((𝕆).mul u' y))] at n4
    have n5 : nrm d * nrm ((𝕆).add ((𝕆).mul x' A) ((𝕆).mul u' y)) = 4 := Int.ofNat.inj n4
    cases four_cases _ _ n5 with
    | inl h1 =>
      have hd1 : en d = 1 := (Euc11.nrm_cast d).symm.trans (congrArg Int.ofNat h1)
      have bz : (𝕆).add ((𝕆).mul x X) ((𝕆).mul u Y) = d := by rw [hd]; lib_ring
      cases Unit11.unit d hd1 with
      | inl p =>
        exact ⟨X, Y, bz.trans p⟩
      | inr q =>
        refine ⟨(𝕆).neg X, (𝕆).neg Y, ?_⟩
        calc (𝕆).add ((𝕆).mul x ((𝕆).neg X)) ((𝕆).mul u ((𝕆).neg Y))
            = (𝕆).neg ((𝕆).add ((𝕆).mul x X) ((𝕆).mul u Y)) := by lib_ring
          _ = (𝕆).neg (-1, 0) := by rw [bz, q]
          _ = (𝕆).one := Prod.ext (show -(-1 : Int) = 1 by lib_int) (show -(0 : Int) = 0 by lib_int)
    | inr h =>
      cases h with
      | inl h2 => exact absurd (NormSmall.no_two d h2) (fun f => f)
      | inr h3 =>
        rw [h3, Nat.mul_one] at n5
        have hd4 : en d = 4 := (Euc11.nrm_cast d).symm.trans (congrArg Int.ofNat n5)
        rw [hx, hu, Euc11.en_mul, Euc11.en_mul, hd4, hodd] at hn
        have z : 2 * (2 * (en x' + en u') - 2 * k - 1) = 0 := by
          generalize en x' = P at hn ⊢
          generalize en u' = Q at hn ⊢
          calc 2 * (2 * (P + Q) - 2 * k - 1) = 4 * P + 4 * Q - 2 * (2 * k + 1) := by lib_int
            _ = 2 * (2 * k + 1) - 2 * (2 * k + 1) := by rw [hn]
            _ = 0 := by lib_int
        cases LibInt.int_noZD _ _ z with
        | inl t => exact absurd (Int.ofNat.inj t) (fun f => Nat.noConfusion f)
        | inr t =>
          have t' : 2 * (en x' + en u') - 2 * k - 1 = 0 := t
          refine (GaussInt.int_odd_ne_even k (en x' + en u') ?_).elim
          generalize en x' + en u' = E at t' ⊢
          calc 2 * k + 1 = 2 * k + 1 + (2 * E - 2 * k - 1) := by rw [t']; lib_int
            _ = 2 * E := by lib_int

end Coprime2

#print axioms Coprime2.five_le
#print axioms Coprime2.four_cases
#print axioms Coprime2.en_two
#print axioms Coprime2.coprime2
