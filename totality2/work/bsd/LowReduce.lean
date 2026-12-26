/-
  bsd/LowReduce.lean — BSD goal T39F-E4-5b (a lowering at u = p can be taken in a finite box): if
  Open.BSDF.LowerAt E p 1 with p >= 1, there is one with 0 <= r < p^2, 0 <= s < p, 0 <= t < p^3. The shifts of
  bsd/LowerShift move r by p^2 rho (changing t), then s by p sigma, then t by p^3 tau, with rho, sigma, tau the
  quotients of the hand-proved division bsd/IntDivMod.int_divmod.
    one_pow       ipow p 1 = p
    lower_low, low_lower   LowerAt E p 1 is LowerShift.Low E p for some (r, s, t)
    red_r, red_s, red_t    one coordinate into its range
    reduce        LowerAt E p 1 gives a lowering with r < p^2, s < p, t < p^3
  Lean 4 core plus bsd/LowerShift, bsd/IntDivMod, lib/Order. Proofs by hand.
-/
import bsd.LowerShift
import bsd.IntDivMod
import lib.Order

namespace LowReduce
open LibInt Open.BSDF LowerShift

theorem one_pow (p : Nat) : ipow (Int.ofNat p) 1 = Int.ofNat p := by
  show 1 * Int.ofNat p = Int.ofNat p
  lib_int

theorem lower_low (E : WCurve) (p : Nat) (h : LowerAt E p 1) : ∃ r s t : Int, Low E (Int.ofNat p) r s t := by
  obtain ⟨r, s, t, h⟩ := h
  rw [one_pow] at h
  exact ⟨r, s, t, h⟩

theorem low_lower (E : WCurve) (p : Nat) (r s t : Int) (h : Low E (Int.ofNat p) r s t) : LowerAt E p 1 := by
  refine ⟨r, s, t, ?_⟩
  rw [one_pow]
  exact h

theorem red_r (E : WCurve) (p : Nat) (hp2 : 0 < p * p) (r s t : Int) (h : Low E (Int.ofNat p) r s t) :
    ∃ r0 : Nat, ∃ t' : Int, r0 < p * p ∧ Low E (Int.ofNat p) (Int.ofNat r0) s t' := by
  obtain ⟨q, r0, hr0, e⟩ := IntDivMod.int_divmod (p * p) hp2 r
  have h2 := shift_r E (Int.ofNat p) r s t (-q) h
  have c : Int.ofNat (p * p) = Int.ofNat p * Int.ofNat p := rfl
  have e2 : r + Int.ofNat p * Int.ofNat p * (-q) = Int.ofNat r0 := by
    rw [e, c]
    lib_int
  rw [e2] at h2
  exact ⟨r0, _, hr0, h2⟩

theorem red_s (E : WCurve) (p : Nat) (hp : 0 < p) (r s t : Int) (h : Low E (Int.ofNat p) r s t) :
    ∃ s0 : Nat, s0 < p ∧ Low E (Int.ofNat p) r (Int.ofNat s0) t := by
  obtain ⟨q, s0, hs0, e⟩ := IntDivMod.int_divmod p hp s
  have h2 := shift_s E (Int.ofNat p) r s t (-q) h
  have e2 : s + Int.ofNat p * (-q) = Int.ofNat s0 := by
    rw [e]
    lib_int
  rw [e2] at h2
  exact ⟨s0, hs0, h2⟩

theorem red_t (E : WCurve) (p : Nat) (hp3 : 0 < p * p * p) (r s t : Int) (h : Low E (Int.ofNat p) r s t) :
    ∃ t0 : Nat, t0 < p * p * p ∧ Low E (Int.ofNat p) r s (Int.ofNat t0) := by
  obtain ⟨q, t0, ht0, e⟩ := IntDivMod.int_divmod (p * p * p) hp3 t
  have h2 := shift_t E (Int.ofNat p) r s t (-q) h
  have c : Int.ofNat (p * p * p) = Int.ofNat p * Int.ofNat p * Int.ofNat p := rfl
  have e2 : t + Int.ofNat p * Int.ofNat p * Int.ofNat p * (-q) = Int.ofNat t0 := by
    rw [e, c]
    lib_int
  rw [e2] at h2
  exact ⟨t0, ht0, h2⟩

/-- **A lowering at u = p can be taken with r < p^2, s < p, t < p^3.** -/
theorem reduce (E : WCurve) (p : Nat) (hp : 0 < p) (h : LowerAt E p 1) :
    ∃ r0 s0 t0 : Nat, r0 < p * p ∧ s0 < p ∧ t0 < p * p * p ∧
      Low E (Int.ofNat p) (Int.ofNat r0) (Int.ofNat s0) (Int.ofNat t0) := by
  have hp2 : 0 < p * p := LibOrd.pos_mul hp hp
  have hp3 : 0 < p * p * p := LibOrd.pos_mul hp2 hp
  obtain ⟨r, s, t, h0⟩ := lower_low E p h
  obtain ⟨r0, t1, hr0, h1⟩ := red_r E p hp2 r s t h0
  obtain ⟨s0, hs0, h2⟩ := red_s E p hp _ s t1 h1
  obtain ⟨t0, ht0, h3⟩ := red_t E p hp3 _ _ t1 h2
  exact ⟨r0, s0, t0, hr0, hs0, ht0, h3⟩

end LowReduce

#print axioms LowReduce.one_pow
#print axioms LowReduce.lower_low
#print axioms LowReduce.low_lower
#print axioms LowReduce.red_r
#print axioms LowReduce.red_s
#print axioms LowReduce.red_t
#print axioms LowReduce.reduce
