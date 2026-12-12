/-
  lang/HermMin — T51 / G4 (b1) at all n, (sw2a) end: **a positive binary Hermitian form over O = ℤ[θ] of determinant 1,
  a N α + Tr(ᾱ b β) + c N β with a c − N b = 1, takes the value 1 or 2 at some (α, β) ≠ 0**
  (HermRed with D = 1 gives v² ≤ 8; positivity from a·H = N(a α + b β) + (a c − N b) N β).
  Lean 4 core only, proofs by hand (lib_int, lib_nat), no axioms.
-/
import lang.HermRed

namespace HermMin

open Euc11 (en nrm)
open HermRed (H ml cj tr)

def sc (a : Int) (z : Int × Int) : Int × Int := (a * z.1, a * z.2)

def add (x y : Int × Int) : Int × Int := (x.1 + y.1, x.2 + y.2)

/-- **a·H = N(a α + b β) + (a c − N b) N β.** -/
theorem aH (a c : Nat) (b α β : Int × Int) :
    ((a : Nat) : Int) * H a b c α β = en (add (sc (a : Int) α) (ml b β)) + (((a : Nat) : Int) * ((c : Nat) : Int) - en b) * en β := by
  show ((a : Nat) : Int) * ((((a : Nat) : Int)) * ((α.1) * (α.1) + (α.1) * (α.2) + 3 * ((α.2) * (α.2))) + (2 * (((α.1) + (α.2)) * ((b.1) * (β.1) - 3 * ((b.2) * (β.2))) - 3 * ((-(α.2)) * ((b.1) * (β.2) + (b.2) * (β.1) + (b.2) * (β.2)))) + (((α.1) + (α.2)) * ((b.1) * (β.2) + (b.2) * (β.1) + (b.2) * (β.2)) + (-(α.2)) * ((b.1) * (β.1) - 3 * ((b.2) * (β.2))) + (-(α.2)) * ((b.1) * (β.2) + (b.2) * (β.1) + (b.2) * (β.2)))) + (((c : Nat) : Int)) * ((β.1) * (β.1) + (β.1) * (β.2) + 3 * ((β.2) * (β.2)))) =
    (((((a : Nat) : Int) * α.1) + ((b.1) * (β.1) - 3 * ((b.2) * (β.2)))) * ((((a : Nat) : Int) * α.1) + ((b.1) * (β.1) - 3 * ((b.2) * (β.2)))) + ((((a : Nat) : Int) * α.1) + ((b.1) * (β.1) - 3 * ((b.2) * (β.2)))) * ((((a : Nat) : Int) * α.2) + ((b.1) * (β.2) + (b.2) * (β.1) + (b.2) * (β.2))) + 3 * (((((a : Nat) : Int) * α.2) + ((b.1) * (β.2) + (b.2) * (β.1) + (b.2) * (β.2))) * ((((a : Nat) : Int) * α.2) + ((b.1) * (β.2) + (b.2) * (β.1) + (b.2) * (β.2))))) + (((a : Nat) : Int) * ((c : Nat) : Int) - ((b.1) * (b.1) + (b.1) * (b.2) + 3 * ((b.2) * (b.2)))) * ((β.1) * (β.1) + (β.1) * (β.2) + 3 * ((β.2) * (β.2)))
  lib_int

theorem H_zero (a c : Nat) (b α : Int × Int) : H a b c α (0, 0) = ((a : Nat) : Int) * en α := by
  show (((a : Nat) : Int)) * ((α.1) * (α.1) + (α.1) * (α.2) + 3 * ((α.2) * (α.2))) + (2 * (((α.1) + (α.2)) * ((b.1) * (0) - 3 * ((b.2) * (0))) - 3 * ((-(α.2)) * ((b.1) * (0) + (b.2) * (0) + (b.2) * (0)))) + (((α.1) + (α.2)) * ((b.1) * (0) + (b.2) * (0) + (b.2) * (0)) + (-(α.2)) * ((b.1) * (0) - 3 * ((b.2) * (0))) + (-(α.2)) * ((b.1) * (0) + (b.2) * (0) + (b.2) * (0)))) + (((c : Nat) : Int)) * ((0) * (0) + (0) * (0) + 3 * ((0) * (0))) = ((a : Nat) : Int) * ((α.1) * (α.1) + (α.1) * (α.2) + 3 * ((α.2) * (α.2)))
  lib_int

/-- x + y = 0 in ℕ ⇒ y = 0. -/
theorem add_zero_right (x y : Nat) (h : x + y = 0) : y = 0 := by
  match y, h with
  | 0, _ => rfl
  | y + 1, h => exact (Nat.not_succ_le_zero (x + y) (Nat.le_of_eq h)).elim

/-- (a0 + 1) m = 0 ⇒ m = 0. -/
theorem mul_zero_right (a0 m : Nat) (h : (a0 + 1) * m = 0) : m = 0 := by
  match m, h with
  | 0, _ => rfl
  | m + 1, h =>
    have e : (a0 + 1) * (m + 1) = (a0 * m + a0 + m) + 1 := by lib_nat
    rw [e] at h
    exact (Nat.not_succ_le_zero _ (Nat.le_of_eq h)).elim

/-- **min 1 or 2.** -/
theorem min12 (a0 c : Nat) (b : Int × Int) (hE : ((a0 + 1 : Nat) : Int) * ((c : Nat) : Int) - en b = 1) :
    ∃ α β : Int × Int, ¬(α = (0, 0) ∧ β = (0, 0)) ∧ ∃ v : Nat, (v : Int) = H (a0 + 1) b c α β ∧ (v = 1 ∨ v = 2) := by
  match HermRed.red (a0 + 1) a0 c b 1 (Nat.le_refl _) hE with
  | ⟨α, β, hnz, v, hv, hv8⟩ =>
    refine ⟨α, β, hnz, v, hv, ?_⟩
    have hI : (((a0 + 1) * v : Nat) : Int) = ((nrm (add (sc ((a0 + 1 : Nat) : Int) α) (ml b β)) + nrm β : Nat) : Int) := by
      show ((a0 + 1 : Nat) : Int) * (v : Int) = Int.ofNat (nrm (add (sc ((a0 + 1 : Nat) : Int) α) (ml b β))) + Int.ofNat (nrm β)
      rw [Euc11.nrm_cast, Euc11.nrm_cast, hv, aH, hE]
      lib_int
    have hN : (a0 + 1) * v = nrm (add (sc ((a0 + 1 : Nat) : Int) α) (ml b β)) + nrm β := Int.ofNat.inj hI
    match v, hv, hv8, hN with
    | 0, hv, _, hN =>
      have hb0 : nrm β = 0 := add_zero_right _ _ hN.symm
      have hβ : β = (0, 0) := Euc11.nrm_zero β hb0
      rw [hβ, H_zero] at hv
      have hJ : Int.ofNat ((a0 + 1) * nrm α) = Int.ofNat 0 := by
        show ((a0 + 1 : Nat) : Int) * Int.ofNat (nrm α) = 0
        rw [Euc11.nrm_cast]; exact hv.symm
      have ha0 : nrm α = 0 := mul_zero_right a0 _ (Int.ofNat.inj hJ)
      exact (hnz ⟨Euc11.nrm_zero α ha0, hβ⟩).elim
    | 1, _, _, _ => exact Or.inl rfl
    | 2, _, _, _ => exact Or.inr rfl
    | v + 3, _, hv8, _ =>
      have e : (v + 3) * (v + 3) = (v * v + 6 * v) + 9 := by lib_nat
      rw [e] at hv8
      exact (Nat.not_succ_le_self 8 (Nat.le_trans (Nat.le_add_left 9 (v * v + 6 * v)) hv8)).elim

end HermMin

#print axioms HermMin.sc
#print axioms HermMin.add
#print axioms HermMin.aH
#print axioms HermMin.H_zero
#print axioms HermMin.add_zero_right
#print axioms HermMin.mul_zero_right
#print axioms HermMin.min12
