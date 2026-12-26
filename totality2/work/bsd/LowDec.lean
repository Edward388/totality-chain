/-
  bsd/LowDec.lean — BSD goal T39F-E4-5c (deciding a lowering at u = p): a Boolean test lowB E p, which runs over the
  box r < p^2, s < p, t < p^3 of bsd/LowReduce and checks the five divisibilities with a hand-proved divisibility
  test (lib/ModN.md on the absolute value), is true exactly when Open.BSDF.LowerAt E p 1. So whether the model E
  is minimal at p (no lowering) is decided by evaluating lowB.
    absH, dvdB              absolute value and the divisibility test
    dvdB_sound, dvdB_complete   p | x exactly when dvdB p x = true (p > 0)
    band_l, band_r, band_i  Boolean and
    anyN, anyN_ex, anyN_intro   a bounded search
    lowC, lowB              the tests
    lowC_sound, lowC_complete
    lowB_sound, lowB_complete, not_lower   lowB E p = true <-> LowerAt E p 1
  Lean 4 core plus bsd/LowReduce, lib/ModN. Proofs by hand.
-/
import bsd.LowReduce
import lib.ModN

namespace LowDec
open LibInt Open.BSDF LowerShift LibMod

/-- |x| as a natural number. -/
def absH : Int → Nat
  | Int.ofNat n => n
  | Int.negSucc n => n + 1

/-- The divisibility test. -/
def dvdB (p : Nat) (x : Int) : Bool := Nat.beq (md p (absH x)) 0

theorem dvdB_sound {p : Nat} (x : Int) (h : dvdB p x = true) : Int.ofNat p ∣ x := by
  have hz : md p (absH x) = 0 := beq_true h
  obtain ⟨q, hq⟩ := dvd_of_md_zero hz
  cases x with
  | ofNat n => exact ⟨Int.ofNat q, congrArg Int.ofNat hq⟩
  | negSucc n =>
    have e : Int.ofNat n + 1 = Int.ofNat p * Int.ofNat q := congrArg Int.ofNat hq
    refine ⟨-(Int.ofNat q), ?_⟩
    rw [IntDivMod.neg_succ, e]
    lib_int

theorem absH_neg : ∀ k : Nat, absH (Int.negOfNat k) = k
  | 0 => rfl
  | _ + 1 => rfl

theorem absH_mul (p : Nat) : ∀ c : Int, absH (Int.ofNat p * c) = p * absH c
  | Int.ofNat _ => rfl
  | Int.negSucc m => absH_neg (p * Nat.succ m)

theorem dvdB_complete {p : Nat} (hp : 0 < p) (x : Int) (h : Int.ofNat p ∣ x) : dvdB p x = true := by
  obtain ⟨c, hc⟩ := h
  have hm : md p (absH x) = 0 := by
    rw [hc, absH_mul]
    exact md_zero_of_dvd hp ⟨absH c, rfl⟩
  show Nat.beq (md p (absH x)) 0 = true
  rw [hm]
  exact beq_self 0

theorem band_l {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with
  | false => exact Bool.noConfusion h
  | true => rfl

theorem band_r {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with
  | false => exact Bool.noConfusion h
  | true => exact h

theorem band_i {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  rw [ha, hb]
  rfl

/-- Is there an i < n with f i? -/
def anyN : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | n + 1, f => f n || anyN n f

theorem anyN_ex : ∀ (n : Nat) (f : Nat → Bool), anyN n f = true → ∃ i, i < n ∧ f i = true
  | 0, _, h => Bool.noConfusion h
  | n + 1, f, h => by
    cases hf : f n with
    | true => exact ⟨n, Nat.lt_succ_self n, hf⟩
    | false =>
      have h1 : (f n || anyN n f) = true := h
      rw [hf] at h1
      obtain ⟨i, hi, hfi⟩ := anyN_ex n f h1
      exact ⟨i, Nat.lt_succ_of_lt hi, hfi⟩

theorem anyN_intro : ∀ (n : Nat) (f : Nat → Bool) (i : Nat), i < n → f i = true → anyN n f = true
  | 0, _, i, hi, _ => absurd hi (Nat.not_lt_zero i)
  | n + 1, f, i, hi, hfi => by
    show (f n || anyN n f) = true
    cases Nat.lt_or_ge i n with
    | inl h =>
      rw [anyN_intro n f i h hfi]
      cases f n <;> rfl
    | inr h =>
      have e : i = n := Nat.le_antisymm (Nat.le_of_lt_succ hi) h
      rw [← e, hfi]
      rfl

/-- The five divisibilities for (r, s, t) with u = p. -/
def lowC (E : WCurve) (p : Nat) (r s t : Int) : Bool :=
  dvdB p (E.a1 + 2 * s) && dvdB (p * p) (E.a2 - s * E.a1 + 3 * r - s * s) && dvdB (p * p * p) (E.a3 + r * E.a1 + 2 * t) &&
    dvdB (p * p * p * p) (E.a4 - s * E.a3 + 2 * r * E.a2 - (t + r * s) * E.a1 + 3 * r * r - 2 * s * t) && dvdB (p * p * p * p * p * p) (E.a6 + r * E.a4 + r * r * E.a2 + r * r * r - t * E.a3 - t * t - r * t * E.a1)

/-- The search over the box. -/
def lowB (E : WCurve) (p : Nat) : Bool :=
  anyN (p * p) (fun r => anyN p (fun s => anyN (p * p * p) (fun t =>
    lowC E p (Int.ofNat r) (Int.ofNat s) (Int.ofNat t))))

theorem lowC_sound (E : WCurve) (p : Nat) (r s t : Int) (h : lowC E p r s t = true) : Low E (Int.ofNat p) r s t :=
  ⟨dvdB_sound _ (band_l (band_l (band_l (band_l h)))), dvdB_sound _ (band_r (band_l (band_l (band_l h)))),
    dvdB_sound _ (band_r (band_l (band_l h))), dvdB_sound _ (band_r (band_l h)), dvdB_sound _ (band_r h)⟩

theorem lowC_complete (E : WCurve) (p : Nat) (hp : 0 < p) (r s t : Int) (h : Low E (Int.ofNat p) r s t) :
    lowC E p r s t = true := by
  have h2 : 0 < p * p := LibOrd.pos_mul hp hp
  have h3 : 0 < p * p * p := LibOrd.pos_mul h2 hp
  have h4 : 0 < p * p * p * p := LibOrd.pos_mul h3 hp
  have h5 : 0 < p * p * p * p * p := LibOrd.pos_mul h4 hp
  have h6 : 0 < p * p * p * p * p * p := LibOrd.pos_mul h5 hp
  obtain ⟨d1, d2, d3, d4, d6⟩ := h
  exact band_i (band_i (band_i (band_i (dvdB_complete hp _ d1) (dvdB_complete h2 _ d2)) (dvdB_complete h3 _ d3))
    (dvdB_complete h4 _ d4)) (dvdB_complete h6 _ d6)

/-- **lowB E p = true gives a lowering at u = p.** -/
theorem lowB_sound (E : WCurve) (p : Nat) (h : lowB E p = true) : LowerAt E p 1 := by
  obtain ⟨r, _, h1⟩ := anyN_ex _ _ h
  obtain ⟨s, _, h2⟩ := anyN_ex _ _ h1
  obtain ⟨t, _, h3⟩ := anyN_ex _ _ h2
  exact LowReduce.low_lower E p _ _ _ (lowC_sound E p _ _ _ h3)

/-- **A lowering at u = p makes lowB E p true.** -/
theorem lowB_complete (E : WCurve) (p : Nat) (hp : 0 < p) (h : LowerAt E p 1) : lowB E p = true := by
  obtain ⟨r0, s0, t0, hr, hs, ht, hl⟩ := LowReduce.reduce E p hp h
  exact anyN_intro _ _ r0 hr (anyN_intro _ _ s0 hs (anyN_intro _ _ t0 ht (lowC_complete E p hp _ _ _ hl)))

/-- **lowB E p = false: E has no lowering at p (minimal at p).** -/
theorem not_lower (E : WCurve) (p : Nat) (hp : 0 < p) (h : lowB E p = false) : ¬ LowerAt E p 1 := fun hl => by
  rw [lowB_complete E p hp hl] at h
  exact Bool.noConfusion h

end LowDec

#print axioms LowDec.dvdB_sound
#print axioms LowDec.absH_neg
#print axioms LowDec.absH_mul
#print axioms LowDec.dvdB_complete
#print axioms LowDec.anyN_ex
#print axioms LowDec.anyN_intro
#print axioms LowDec.lowC_sound
#print axioms LowDec.lowC_complete
#print axioms LowDec.lowB_sound
#print axioms LowDec.lowB_complete
#print axioms LowDec.not_lower
