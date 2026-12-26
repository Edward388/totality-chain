/-
  bsd/LowerOne.lean — BSD goal T39F-E4-1 (minimality is decided at u = p): an integral change of variables with
  u = p^(j+1) (Open.BSDF.LowerAt E p (j+1)) gives one with u = p and the same (r, s, t), since p^i divides
  p^((j+1) i). Hence a model is minimal as soon as no prime p admits LowerAt E p 1.
    lower_one     LowerAt E p (j+1) -> LowerAt E p 1
    minimal_of    (forall p prime, not LowerAt E p 1) -> Minimal E
  Lean 4 core plus stmt/bsdf/Curve, lib/IntRing. Proofs by hand.
-/
import stmt.bsdf.Curve
import lib.IntRing

namespace LowerOne
open LibInt Open.BSDF

/-- **LowerAt with u = p^(j+1) gives LowerAt with u = p.** -/
theorem lower_one (E : WCurve) (p j : Nat) (h : LowerAt E p (j + 1)) : LowerAt E p 1 := by
  obtain ⟨r, s, t, h⟩ := h
  obtain ⟨⟨c1, e1⟩, ⟨c2, e2⟩, ⟨c3, e3⟩, ⟨c4, e4⟩, ⟨c6, e6⟩⟩ := h
  refine ⟨r, s, t, ⟨ipow (Int.ofNat p) j * c1, ?_⟩, ⟨ipow (Int.ofNat p) j * ipow (Int.ofNat p) j * c2, ?_⟩, ⟨ipow (Int.ofNat p) j * ipow (Int.ofNat p) j * ipow (Int.ofNat p) j * c3, ?_⟩,
    ⟨ipow (Int.ofNat p) j * ipow (Int.ofNat p) j * ipow (Int.ofNat p) j * ipow (Int.ofNat p) j * c4, ?_⟩, ⟨ipow (Int.ofNat p) j * ipow (Int.ofNat p) j * ipow (Int.ofNat p) j * ipow (Int.ofNat p) j * ipow (Int.ofNat p) j * ipow (Int.ofNat p) j * c6, ?_⟩⟩
  · rw [e1]
    show (ipow (Int.ofNat p) j * Int.ofNat p) * c1 = (1 * Int.ofNat p) * (ipow (Int.ofNat p) j * c1)
    lib_int
  · rw [e2]
    show (ipow (Int.ofNat p) j * Int.ofNat p) * (ipow (Int.ofNat p) j * Int.ofNat p) * c2 = (1 * Int.ofNat p) * (1 * Int.ofNat p) * (ipow (Int.ofNat p) j * ipow (Int.ofNat p) j * c2)
    lib_int
  · rw [e3]
    show (ipow (Int.ofNat p) j * Int.ofNat p) * (ipow (Int.ofNat p) j * Int.ofNat p) * (ipow (Int.ofNat p) j * Int.ofNat p) * c3 = (1 * Int.ofNat p) * (1 * Int.ofNat p) * (1 * Int.ofNat p) * (ipow (Int.ofNat p) j * ipow (Int.ofNat p) j * ipow (Int.ofNat p) j * c3)
    lib_int
  · rw [e4]
    show (ipow (Int.ofNat p) j * Int.ofNat p) * (ipow (Int.ofNat p) j * Int.ofNat p) * (ipow (Int.ofNat p) j * Int.ofNat p) * (ipow (Int.ofNat p) j * Int.ofNat p) * c4 = (1 * Int.ofNat p) * (1 * Int.ofNat p) * (1 * Int.ofNat p) * (1 * Int.ofNat p) * (ipow (Int.ofNat p) j * ipow (Int.ofNat p) j * ipow (Int.ofNat p) j * ipow (Int.ofNat p) j * c4)
    lib_int
  · rw [e6]
    show (ipow (Int.ofNat p) j * Int.ofNat p) * (ipow (Int.ofNat p) j * Int.ofNat p) * (ipow (Int.ofNat p) j * Int.ofNat p) * (ipow (Int.ofNat p) j * Int.ofNat p) * (ipow (Int.ofNat p) j * Int.ofNat p) * (ipow (Int.ofNat p) j * Int.ofNat p) * c6 = (1 * Int.ofNat p) * (1 * Int.ofNat p) * (1 * Int.ofNat p) * (1 * Int.ofNat p) * (1 * Int.ofNat p) * (1 * Int.ofNat p) * (ipow (Int.ofNat p) j * ipow (Int.ofNat p) j * ipow (Int.ofNat p) j * ipow (Int.ofNat p) j * ipow (Int.ofNat p) j * ipow (Int.ofNat p) j * c6)
    lib_int

/-- **A model is minimal when no prime admits a change of variables with u = p.** -/
theorem minimal_of (E : WCurve) (H : ∀ p, Prime p → ¬ LowerAt E p 1) : Minimal E := by
  intro p k hp hk hl
  cases k with
  | zero => exact Nat.not_succ_le_zero 0 hk
  | succ j => exact H p hp (lower_one E p j hl)

end LowerOne

#print axioms LowerOne.lower_one
#print axioms LowerOne.minimal_of
