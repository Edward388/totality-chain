/-
  lib/acc/AccTopOne.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, ACC0[p^e] case): the top majority
  over any list of seeds, read from one polynomial under one modulus. For seeds σ with polynomials P σ, take
  P σ ^ k (p = k + 1 prime): every seed then has a bit modulo p (AccSeedBit.bit_pow), a good seed keeps its correct
  bit f, and if more than half of the seeds are good the top threshold of bmod (p^(2^j)) of the one polynomial
  Σ_σ ampI j (P σ ^ k) is f (AccTopSum.top_sum). The seed set is an explicit list, so it can be the short seeds.
    polsL, bitsL, lenS, goodC     polynomials, bits, number of seeds, number of good seeds
    match_all                     MatchB p v (polsL …) (bitsL …) for every list of seeds
    good_le_agree                 good seeds give bit f: goodC ≤ agree f (bitsL …)
    top_one                       |ss| < 2 · #good  ∧  2 |ss| ≤ p^(2^j)  ⇒  majZ |ss| (bmod p^(2^j) (Σ …)(v)) = f
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSeedModP

namespace LibAccTopOne
open LibInt LibAccMultilin LibAccEsymB LibAccSubstI LibAccEvalI LibAccBMod LibAccGateI LibAccTopMaj LibAccMajSum
  LibAccTopSum LibAccSeedBit

variable {α : Type}

def polsL (k : Nat) (P : α → PolI) : List α → List PolI
  | [] => []
  | σ :: ss => powP (P σ) k :: polsL k P ss

/-- the bit of each seed: bmod p of the Fermat power, read as 1 or not. -/
def bitsL (k : Nat) (v : Nat → Int) (P : α → PolI) : List α → List Bool
  | [] => []
  | σ :: ss => decide (bmod (k + 1) (powZ (evalI (P σ) v) k) = 1) :: bitsL k v P ss

def lenS : List α → Nat
  | [] => 0
  | _ :: ss => lenS ss + 1

def goodC (g : α → Bool) : List α → Nat
  | [] => 0
  | σ :: ss => bv (g σ) + goodC g ss

theorem lenB_bits (k : Nat) (v : Nat → Int) (P : α → PolI) : ∀ ss : List α, lenB (bitsL k v P ss) = lenS ss
  | [] => rfl
  | _ :: ss => by show lenB (bitsL k v P ss) + 1 = lenS ss + 1; rw [lenB_bits k v P ss]

theorem bit_read {k : Nat} (hk : 1 ≤ k) (hq : LibZp.Prime1 k) (y : Int) :
    bmod (k + 1) (powZ y k) = bInt (decide (bmod (k + 1) (powZ y k) = 1)) := by
  cases bit_pow hk hq y with
  | inl h0 => rw [h0]; rfl
  | inr h1 => rw [h1]; rfl

theorem match_all {k : Nat} (hk : 1 ≤ k) (hq : LibZp.Prime1 k) (v : Nat → Int) (P : α → PolI) :
    ∀ ss : List α, MatchB (k + 1) v (polsL k P ss) (bitsL k v P ss)
  | [] => rfl
  | σ :: ss => ⟨by rw [evalI_powP]; exact bit_read hk hq _, match_all hk hq v P ss⟩

theorem bit_good {k : Nat} (hk : 1 ≤ k) (y : Int) (f : Bool) (h : bmod (k + 1) y = bInt f) :
    decide (bmod (k + 1) (powZ y k) = 1) = f := by
  rw [bit_keep hk y f h]; cases f <;> rfl

theorem good_le_agree {k : Nat} (hk : 1 ≤ k) (v : Nat → Int) (P : α → PolI) (g : α → Bool) (f : Bool)
    (hg : ∀ σ, g σ = true → bmod (k + 1) (evalI (P σ) v) = bInt f) :
    ∀ ss : List α, goodC g ss ≤ agree f (bitsL k v P ss)
  | [] => by cases f <;> exact Nat.le_refl 0
  | σ :: ss => by
    have ih := good_le_agree hk v P g f hg ss
    cases f with
    | true =>
      show bv (g σ) + goodC g ss ≤ bv (decide (bmod (k + 1) (powZ (evalI (P σ) v) k) = 1)) + cntB (bitsL k v P ss)
      cases hgs : g σ with
      | true => rw [bit_good hk _ true (hg σ hgs)]; exact Nat.add_le_add_left ih 1
      | false => exact Nat.add_le_add (Nat.zero_le _) ih
    | false =>
      show bv (g σ) + goodC g ss ≤ bv (!decide (bmod (k + 1) (powZ (evalI (P σ) v) k) = 1)) + cntF (bitsL k v P ss)
      cases hgs : g σ with
      | true => rw [bit_good hk _ false (hg σ hgs)]; exact Nat.add_le_add_left ih 1
      | false => exact Nat.add_le_add (Nat.zero_le _) ih

/-- **Top majority over a list of seeds, one polynomial, one modulus.** -/
theorem top_one {k : Nat} (hk : 1 ≤ k) (hq : LibZp.Prime1 k) (j : Nat) (v : Nat → Int) (P : α → PolI)
    (ss : List α) (g : α → Bool) (f : Bool) (hg : ∀ σ, g σ = true → bmod (k + 1) (evalI (P σ) v) = bInt f)
    (hmaj : lenS ss < 2 * goodC g ss) (hS : 2 * lenS ss ≤ sqNat (k + 1) j) :
    majZ (lenS ss) (bmod (sqNat (k + 1) j) (evalI (sumP (ampL j (polsL k P ss))) v)) = f := by
  have h := top_sum (Nat.zero_lt_succ k) j v (polsL k P ss) (bitsL k v P ss) (match_all hk hq v P ss)
    (by rw [lenB_bits]; exact hS) f
    (by rw [lenB_bits]; exact Nat.lt_of_lt_of_le hmaj (Nat.mul_le_mul_left 2 (good_le_agree hk v P g f hg ss)))
  rw [lenB_bits] at h
  exact h

end LibAccTopOne

#print axioms LibAccTopOne.lenB_bits
#print axioms LibAccTopOne.bit_read
#print axioms LibAccTopOne.match_all
#print axioms LibAccTopOne.bit_good
#print axioms LibAccTopOne.good_le_agree
#print axioms LibAccTopOne.top_one
