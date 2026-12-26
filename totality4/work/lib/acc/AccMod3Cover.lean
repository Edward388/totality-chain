/-
  lib/acc/AccMod3Cover.lean — T46 shared library, P vs NP cell 5' (round 798). **Three residues cover Z_3.** A function
  F with period 3 that vanishes at s, s + r and s + 2r (r = 1 or r = 2) vanishes everywhere (cover3). Used for clusters
  of MOD_6 gates with equal weights mod 3: their XOR is one function of the weighted sum mod 3, and removing zero, one or
  two inputs of the same residue reaches all three residues. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMixW3
namespace LibAccMod3Cover
set_option autoImplicit false

theorem per_mul3 (F : Nat → Bool) (hp : ∀ v, F (v + 3) = F v) (v : Nat) : ∀ k, F (v + 3 * k) = F v
  | 0 => rfl
  | k + 1 => by
    have e : v + 3 * (k + 1) = v + 3 * k + 3 := by rw [Nat.mul_succ, ← Nat.add_assoc]
    rw [e, hp]; exact per_mul3 F hp v k

theorem from_three (F : Nat → Bool) (hp : ∀ v, F (v + 3) = F v) (s : Nat)
    (h0 : F s = false) (h1 : F (s + 1) = false) (h2 : F (s + 2) = false) : ∀ x, F (s + x) = false
  | 0 => h0
  | 1 => h1
  | 2 => h2
  | x + 3 => by
    have e : s + (x + 3) = s + x + 3 := by rw [Nat.add_assoc]
    rw [e, hp]; exact from_three F hp s h0 h1 h2 x

/-- **A period-3 function vanishing at s, s + r, s + 2r (r = 1 or 2) vanishes everywhere.** -/
theorem cover3 (F : Nat → Bool) (hp : ∀ v, F (v + 3) = F v) (s r : Nat) (hr : r = 1 ∨ r = 2)
    (a : F s = false) (b : F (s + r) = false) (c : F (s + 2 * r) = false) : ∀ x, F x = false := by
  have all : ∀ x, F (s + x) = false := by
    rcases hr with h | h
    · rw [h] at b c; exact from_three F hp s a b c
    · rw [h] at b c
      have c' : F (s + 1) = false := by
        have e : s + 2 * 2 = s + 1 + 3 := rfl
        rw [e, hp] at c; exact c
      exact from_three F hp s a c' b
  intro x
  have e : x + 3 * s = s + (x + 2 * s) := by
    rw [Nat.add_comm s, Nat.add_assoc, Nat.succ_mul 2 s, Nat.add_comm (2 * s) s]
  rw [← per_mul3 F hp x s, e]; exact all _

end LibAccMod3Cover

#print axioms LibAccMod3Cover.per_mul3
#print axioms LibAccMod3Cover.from_three
#print axioms LibAccMod3Cover.cover3
