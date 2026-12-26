/-
  bsd/LowerModel.lean — BSD goal T39F-E4-3 (the lowered model): if Open.BSDF.LowerAt E p k with p >= 2, the
  quotients given by the divisibilities form an integral model E' carried to E by x = u^2 x' + r,
  y = u^3 y' + s u^2 x' + t with u = p^k /= 0 (the equations of Open.BSDF.IsoZ), and, given the open polynomial
  identity DiscIso.D4Shift, u^12 disc E' = disc E (bsd/DiscIso.disc_iso): the descent step on |disc|.
    ofNat_ne      p >= 2 gives (p : Int) /= 0
    ipow_ne       z /= 0 gives z^n /= 0
    lower_model   the lowered model and its equations
    disc_lower    D4Shift -> u^12 disc E' = disc E for the lowered model
  Lean 4 core plus bsd/DiscIso, bsd/LowerOne. Proofs by hand.
-/
import bsd.DiscIso
import bsd.LowerOne

namespace LowerModel
open LibInt Open.BSDF

theorem ofNat_ne (p : Nat) (hp : 2 ≤ p) : Int.ofNat p ≠ 0 := fun h => by
  have e : p = 0 := Int.ofNat.inj h
  rw [e] at hp
  exact Nat.not_succ_le_zero 1 hp

theorem ipow_ne (z : Int) (hz : z ≠ 0) : ∀ n, ipow z n ≠ 0
  | 0 => fun h => Nat.noConfusion (Int.ofNat.inj h)
  | n + 1 => fun h => (LibInt.int_noZD (ipow z n) z h).elim (ipow_ne z hz n) hz

/-- **The lowered model.** -/
theorem lower_model (E : WCurve) (p k : Nat) (hp : 2 ≤ p) (h : LowerAt E p k) :
    ∃ E' : WCurve, ∃ r s t : Int, ipow (Int.ofNat p) k ≠ 0 ∧
      ipow (Int.ofNat p) k * E'.a1 = E.a1 + 2 * s ∧
      ipow (Int.ofNat p) k * ipow (Int.ofNat p) k * E'.a2 = E.a2 - s * E.a1 + 3 * r - s * s ∧
      ipow (Int.ofNat p) k * ipow (Int.ofNat p) k * ipow (Int.ofNat p) k * E'.a3 = E.a3 + r * E.a1 + 2 * t ∧
      ipow (Int.ofNat p) k * ipow (Int.ofNat p) k * ipow (Int.ofNat p) k * ipow (Int.ofNat p) k * E'.a4 =
        E.a4 - s * E.a3 + 2 * r * E.a2 - (t + r * s) * E.a1 + 3 * r * r - 2 * s * t ∧
      ipow (Int.ofNat p) k * ipow (Int.ofNat p) k * ipow (Int.ofNat p) k * ipow (Int.ofNat p) k * ipow (Int.ofNat p) k * ipow (Int.ofNat p) k * E'.a6 =
        E.a6 + r * E.a4 + r * r * E.a2 + r * r * r - t * E.a3 - t * t - r * t * E.a1 := by
  obtain ⟨r, s, t, h⟩ := h
  obtain ⟨⟨c1, e1⟩, ⟨c2, e2⟩, ⟨c3, e3⟩, ⟨c4, e4⟩, ⟨c6, e6⟩⟩ := h
  exact ⟨⟨c1, c2, c3, c4, c6⟩, r, s, t, ipow_ne _ (ofNat_ne p hp) k, e1.symm, e2.symm, e3.symm, e4.symm, e6.symm⟩

/-- **The descent step: u^12 disc E' = disc E for the lowered model (given D4Shift).** -/
theorem disc_lower (hs : DiscIso.D4Shift) (E : WCurve) (p k : Nat) (hp : 2 ≤ p) (h : LowerAt E p k) :
    ∃ E' : WCurve, ipow (Int.ofNat p) k ≠ 0 ∧
      ipow (Int.ofNat p) k * ipow (Int.ofNat p) k * ipow (Int.ofNat p) k * ipow (Int.ofNat p) k * ipow (Int.ofNat p) k * ipow (Int.ofNat p) k * (ipow (Int.ofNat p) k * ipow (Int.ofNat p) k * ipow (Int.ofNat p) k * ipow (Int.ofNat p) k * ipow (Int.ofNat p) k * ipow (Int.ofNat p) k) * disc E'
        = disc E := by
  obtain ⟨E', r, s, t, hu, h1, h2, h3, h4, h6⟩ := lower_model E p k hp h
  exact ⟨E', hu, DiscIso.disc_iso hs E' E _ r s t h1 h2 h3 h4 h6⟩

end LowerModel

#print axioms LowerModel.ofNat_ne
#print axioms LowerModel.ipow_ne
#print axioms LowerModel.lower_model
#print axioms LowerModel.disc_lower
