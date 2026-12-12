/-
  lang/ColCert9 — T21, cycle 822: **the box injects into H₁** (the order bound |H₁| ≥ ∏ d_i without counting).
    no_pos     a < d and a = b + d·(m + 1) (as integers) is impossible
    small_eq   0 ≤ a, b < d and a = b + d·k  ⇒  a = b
    zero_eq    a = b + 0·k  ⇒  a = b (free coordinates)
  With ColCert7.lower (Σ c_j w_j ≡ Σ c'_j w_j mod rows ⇒ c_i ≡ c'_i mod d_i), two box vectors
  (0 ≤ c_i, c'_i < d_i) in the same class of H₁ are equal: the ∏ d_i box vectors are pairwise distinct in H₁.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.ColCert7

namespace ColCert9

/-- **no positive multiple fits**: a < d and a = b + d·(m + 1) is impossible. -/
theorem no_pos (a b d m : Nat) (ha : a < d) (h : (a : Int) = (b : Int) + (d : Int) * ((m + 1 : Nat) : Int)) : False := by
  have e : ((b + (d * m + d) : Nat) : Int) = (b : Int) + (d : Int) * ((m + 1 : Nat) : Int) := rfl
  have hn : a = b + (d * m + d) := Int.ofNat.inj (h.trans e.symm)
  have hle : d ≤ a := by
    rw [hn, ← Nat.add_assoc]
    exact Nat.le_add_left d (b + d * m)
  exact Nat.lt_irrefl a (Nat.lt_of_lt_of_le ha hle)

/-- **residues below d are determined by their class**: 0 ≤ a, b < d and a = b + d·k force a = b. -/
theorem small_eq (a b d : Nat) (ha : a < d) (hb : b < d) (k : Int) (h : (a : Int) = (b : Int) + (d : Int) * k) :
    a = b := by
  cases k with
  | ofNat n =>
    cases n with
    | zero =>
      have e : (b : Int) + (d : Int) * Int.ofNat 0 = (b : Int) := rfl
      exact Int.ofNat.inj (h.trans e)
    | succ m => exact (no_pos a b d m ha h).elim
  | negSucc m =>
    have e : Int.negSucc m = -((m + 1 : Nat) : Int) := rfl
    rw [e] at h
    have h2 : (b : Int) = (a : Int) + (d : Int) * ((m + 1 : Nat) : Int) := by
      calc (b : Int) = ((b : Int) + (d : Int) * -((m + 1 : Nat) : Int)) + (d : Int) * ((m + 1 : Nat) : Int) := by lib_int
        _ = (a : Int) + (d : Int) * ((m + 1 : Nat) : Int) := by rw [← h]
    exact (no_pos b a d m hb h2).elim

/-- a free coordinate (d = 0): a = b + 0·k forces a = b. -/
theorem zero_eq (a b k : Int) (h : a = b + 0 * k) : a = b :=
  h.trans (by lib_int)

end ColCert9

#print axioms ColCert9.no_pos
#print axioms ColCert9.small_eq
#print axioms ColCert9.zero_eq
