/-
  lang/HermPrim — T51 / G4 (b1) at all n, (sw2b) primitivity: **for a ≥ 1 and a c − N b = 1, a vector (d α, d β) with
  H(d α, d β) ∈ {1, 2} has N d = 1** (H(dα, dβ) = N d · H(α, β), H(α, β) ≥ 1 by HermMin.aH, and N d ≠ 0, 2).
  So minimal vectors are primitive and (via a Bezout relation) extend to a basis of O².
  Lean 4 core only, proofs by hand (lib_int, lib_nat), no axioms.
-/
import lang.HermMin
import lang.NormSmall

namespace HermPrim

open Euc11 (en nrm)
open HermRed (H ml cj tr)

/-- **H(d α, d β) = N d · H(α, β).** -/
theorem hom (a c : Nat) (b d α β : Int × Int) : H a b c (ml d α) (ml d β) = en d * H a b c α β := by
  show (((a : Nat) : Int)) * (((d.1) * (α.1) - 3 * ((d.2) * (α.2))) * ((d.1) * (α.1) - 3 * ((d.2) * (α.2))) + ((d.1) * (α.1) - 3 * ((d.2) * (α.2))) * ((d.1) * (α.2) + (d.2) * (α.1) + (d.2) * (α.2)) + 3 * (((d.1) * (α.2) + (d.2) * (α.1) + (d.2) * (α.2)) * ((d.1) * (α.2) + (d.2) * (α.1) + (d.2) * (α.2)))) + (2 * ((((d.1) * (α.1) - 3 * ((d.2) * (α.2))) + ((d.1) * (α.2) + (d.2) * (α.1) + (d.2) * (α.2))) * ((b.1) * ((d.1) * (β.1) - 3 * ((d.2) * (β.2))) - 3 * ((b.2) * ((d.1) * (β.2) + (d.2) * (β.1) + (d.2) * (β.2)))) - 3 * ((-((d.1) * (α.2) + (d.2) * (α.1) + (d.2) * (α.2))) * ((b.1) * ((d.1) * (β.2) + (d.2) * (β.1) + (d.2) * (β.2)) + (b.2) * ((d.1) * (β.1) - 3 * ((d.2) * (β.2))) + (b.2) * ((d.1) * (β.2) + (d.2) * (β.1) + (d.2) * (β.2))))) + ((((d.1) * (α.1) - 3 * ((d.2) * (α.2))) + ((d.1) * (α.2) + (d.2) * (α.1) + (d.2) * (α.2))) * ((b.1) * ((d.1) * (β.2) + (d.2) * (β.1) + (d.2) * (β.2)) + (b.2) * ((d.1) * (β.1) - 3 * ((d.2) * (β.2))) + (b.2) * ((d.1) * (β.2) + (d.2) * (β.1) + (d.2) * (β.2))) + (-((d.1) * (α.2) + (d.2) * (α.1) + (d.2) * (α.2))) * ((b.1) * ((d.1) * (β.1) - 3 * ((d.2) * (β.2))) - 3 * ((b.2) * ((d.1) * (β.2) + (d.2) * (β.1) + (d.2) * (β.2)))) + (-((d.1) * (α.2) + (d.2) * (α.1) + (d.2) * (α.2))) * ((b.1) * ((d.1) * (β.2) + (d.2) * (β.1) + (d.2) * (β.2)) + (b.2) * ((d.1) * (β.1) - 3 * ((d.2) * (β.2))) + (b.2) * ((d.1) * (β.2) + (d.2) * (β.1) + (d.2) * (β.2))))) + (((c : Nat) : Int)) * (((d.1) * (β.1) - 3 * ((d.2) * (β.2))) * ((d.1) * (β.1) - 3 * ((d.2) * (β.2))) + ((d.1) * (β.1) - 3 * ((d.2) * (β.2))) * ((d.1) * (β.2) + (d.2) * (β.1) + (d.2) * (β.2)) + 3 * (((d.1) * (β.2) + (d.2) * (β.1) + (d.2) * (β.2)) * ((d.1) * (β.2) + (d.2) * (β.1) + (d.2) * (β.2)))) =
    ((d.1) * (d.1) + (d.1) * (d.2) + 3 * ((d.2) * (d.2))) * ((((a : Nat) : Int)) * ((α.1) * (α.1) + (α.1) * (α.2) + 3 * ((α.2) * (α.2))) + (2 * (((α.1) + (α.2)) * ((b.1) * (β.1) - 3 * ((b.2) * (β.2))) - 3 * ((-(α.2)) * ((b.1) * (β.2) + (b.2) * (β.1) + (b.2) * (β.2)))) + (((α.1) + (α.2)) * ((b.1) * (β.2) + (b.2) * (β.1) + (b.2) * (β.2)) + (-(α.2)) * ((b.1) * (β.1) - 3 * ((b.2) * (β.2))) + (-(α.2)) * ((b.1) * (β.2) + (b.2) * (β.1) + (b.2) * (β.2)))) + (((c : Nat) : Int)) * ((β.1) * (β.1) + (β.1) * (β.2) + 3 * ((β.2) * (β.2))))
  lib_int

/-- a product (a0 + 1) h with h a negative integer is not a natural number. -/
theorem neg_ne (a0 k z : Nat) : ((a0 + 1 : Nat) : Int) * Int.negSucc k ≠ (z : Int) := by
  have e : (a0 + 1) * (k + 1) = (a0 * k + a0 + k) + 1 := by lib_nat
  show Int.negOfNat ((a0 + 1) * (k + 1)) ≠ Int.ofNat z
  rw [e]
  exact fun h => Int.noConfusion h

/-- **H(α, β) is a positive natural number for (α, β) ≠ 0.** -/
theorem pos (a0 c : Nat) (b α β : Int × Int) (hE : ((a0 + 1 : Nat) : Int) * ((c : Nat) : Int) - en b = 1)
    (hnz : ¬(α = (0, 0) ∧ β = (0, 0))) : ∃ h : Nat, H (a0 + 1) b c α β = ((h + 1 : Nat) : Int) := by
  have hI : ((a0 + 1 : Nat) : Int) * H (a0 + 1) b c α β
      = ((nrm (HermMin.add (HermMin.sc ((a0 + 1 : Nat) : Int) α) (ml b β)) + nrm β : Nat) : Int) := by
    show _ = Int.ofNat (nrm (HermMin.add (HermMin.sc ((a0 + 1 : Nat) : Int) α) (ml b β))) + Int.ofNat (nrm β)
    rw [Euc11.nrm_cast, Euc11.nrm_cast, HermMin.aH, hE]
    lib_int
  generalize H (a0 + 1) b c α β = t at hI ⊢
  cases t with
  | negSucc k => exact (neg_ne a0 k _ hI).elim
  | ofNat m =>
    have hN : (a0 + 1) * m = nrm (HermMin.add (HermMin.sc ((a0 + 1 : Nat) : Int) α) (ml b β)) + nrm β := Int.ofNat.inj hI
    match m, hN with
    | m + 1, _ => exact ⟨m, rfl⟩
    | 0, hN =>
      have hb0 : nrm β = 0 := HermMin.add_zero_right _ _ hN.symm
      have hβ : β = (0, 0) := Euc11.nrm_zero β hb0
      have hz0 : nrm (HermMin.add (HermMin.sc ((a0 + 1 : Nat) : Int) α) (ml b β)) = 0 := by
        have t := hN.symm
        rw [hb0] at t
        exact t
      have hsc : HermMin.add (HermMin.sc ((a0 + 1 : Nat) : Int) α) (ml b β) = (0, 0) := Euc11.nrm_zero _ hz0
      rw [hβ] at hsc
      have hs : HermMin.add (HermMin.sc ((a0 + 1 : Nat) : Int) α) (ml b (0, 0)) = HermMin.sc ((a0 + 1 : Nat) : Int) α :=
        Prod.ext (show ((a0 + 1 : Nat) : Int) * α.1 + (b.1 * 0 - 3 * (b.2 * 0)) = ((a0 + 1 : Nat) : Int) * α.1 by lib_int)
          (show ((a0 + 1 : Nat) : Int) * α.2 + (b.1 * 0 + b.2 * 0 + b.2 * 0) = ((a0 + 1 : Nat) : Int) * α.2 by lib_int)
      rw [hs] at hsc
      have he : en (HermMin.sc ((a0 + 1 : Nat) : Int) α) = (((a0 + 1) * (a0 + 1) : Nat) : Int) * en α := by
        show (((a0 + 1 : Nat) : Int) * α.1) * (((a0 + 1 : Nat) : Int) * α.1) + (((a0 + 1 : Nat) : Int) * α.1) * (((a0 + 1 : Nat) : Int) * α.2)
            + 3 * ((((a0 + 1 : Nat) : Int) * α.2) * (((a0 + 1 : Nat) : Int) * α.2))
          = ((a0 + 1 : Nat) : Int) * ((a0 + 1 : Nat) : Int) * (α.1 * α.1 + α.1 * α.2 + 3 * (α.2 * α.2))
        lib_int
      rw [hsc] at he
      have hJ : Int.ofNat (((a0 + 1) * (a0 + 1)) * nrm α) = Int.ofNat 0 := by
        show (((a0 + 1) * (a0 + 1) : Nat) : Int) * Int.ofNat (nrm α) = 0
        rw [Euc11.nrm_cast]; exact he.symm
      have hα0 : nrm α = 0 := HermMin.mul_zero_right ((a0 + 1) * a0 + a0) _
        ((congrArg (fun q => q * nrm α) (show (a0 + 1) * a0 + a0 + 1 = (a0 + 1) * (a0 + 1) by lib_nat)).trans (Int.ofNat.inj hJ))
      exact (hnz ⟨Euc11.nrm_zero α hα0, hβ⟩).elim

/-- **minimal vectors are primitive: H(dα, dβ) ≤ 2 ⇒ N d = 1.** -/
theorem prim (a0 c : Nat) (b d α β : Int × Int) (hE : ((a0 + 1 : Nat) : Int) * ((c : Nat) : Int) - en b = 1)
    (v : Nat) (hv : (v : Int) = H (a0 + 1) b c (ml d α) (ml d β)) (hv1 : 1 ≤ v) (hv2 : v ≤ 2) (hnz : ¬(α = (0, 0) ∧ β = (0, 0))) :
    nrm d = 1 := by
  match pos a0 c b α β hE hnz with
  | ⟨h, hh⟩ =>
    rw [hom, hh, ← Euc11.nrm_cast] at hv
    have hv' : v = nrm d * (h + 1) := Int.ofNat.inj hv
    match NormSmall.small d with
    | Or.inl h0 =>
      rw [h0] at hv'
      have hv0 : v = 0 := hv'.trans (Nat.zero_mul _)
      rw [hv0] at hv1
      exact (Nat.not_succ_le_zero 0 hv1).elim
    | Or.inr (Or.inl h1) => exact h1
    | Or.inr (Or.inr h3) =>
      rw [hv'] at hv2
      have s : 3 * 1 ≤ nrm d * (h + 1) := Nat.mul_le_mul h3 (Nat.le_add_left 1 h)
      exact (Nat.not_succ_le_self 2 (Nat.le_trans s hv2)).elim

end HermPrim

#print axioms HermPrim.hom
#print axioms HermPrim.neg_ne
#print axioms HermPrim.pos
#print axioms HermPrim.prim
