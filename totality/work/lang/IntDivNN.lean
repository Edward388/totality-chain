/-
  lang/IntDivNN — T51 / G4 (b1) at all n, (sw4 s1) tool: **every integer a is q (M + 1) + r with 0 ≤ r < M + 1**
  (FTAChain.div_exists on |a|, shifted for negative a), and the pair version for c ∈ O: c = (r₁, r₂) + (M + 1) W.
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import FTAChain
import lib.IntRing

namespace IntDivNN

theorem lt_of_add (r k m : Nat) (h : r + (k + 1) = m) : r < m :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_self r) (by rw [← h]; exact Nat.succ_le_succ (Nat.le_add_right r k))

theorem lt_of_add' (r k m : Nat) (h : r + (k + 1) = m) : k < m :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (by rw [← h]; exact Nat.le_add_left (k + 1) r)

/-- **a = q (M + 1) + r, 0 ≤ r < M + 1.** -/
theorem div_nn (M : Nat) (a : Int) : ∃ q : Int, ∃ r : Nat, r < M + 1 ∧ a = q * Int.ofNat (M + 1) + Int.ofNat r := by
  cases a with
  | ofNat t =>
    obtain ⟨q, r, k, h1, h2⟩ := FTAChain.div_exists M t
    exact ⟨Int.ofNat q, r, lt_of_add r k (M + 1) h2, congrArg Int.ofNat h1⟩
  | negSucc t =>
    obtain ⟨q, r, k, h1, h2⟩ := FTAChain.div_exists M t
    refine ⟨-Int.ofNat q - 1, k, lt_of_add' r k (M + 1) h2, ?_⟩
    have e1 : Int.ofNat t = Int.ofNat q * Int.ofNat (M + 1) + Int.ofNat r := congrArg Int.ofNat h1
    have e2 : Int.ofNat r + (Int.ofNat k + 1) = Int.ofNat (M + 1) := congrArg Int.ofNat h2
    show -(Int.ofNat t + 1) = _
    rw [e1, ← e2]
    generalize Int.ofNat q = Q
    generalize Int.ofNat r = R
    generalize Int.ofNat k = K
    lib_int

/-- **c = (r₁, r₂) + (M + 1) W with 0 ≤ r₁, r₂ < M + 1** (componentwise). -/
theorem pair_nn (M : Nat) (c : Int × Int) : ∃ W : Int × Int, ∃ r1 r2 : Nat, r1 < M + 1 ∧ r2 < M + 1 ∧
    c = (W.1 * Int.ofNat (M + 1) + Int.ofNat r1, W.2 * Int.ofNat (M + 1) + Int.ofNat r2) := by
  obtain ⟨q1, r1, h1, e1⟩ := div_nn M c.1
  obtain ⟨q2, r2, h2, e2⟩ := div_nn M c.2
  exact ⟨(q1, q2), r1, r2, h1, h2, Prod.ext e1 e2⟩

end IntDivNN

#print axioms IntDivNN.lt_of_add
#print axioms IntDivNN.lt_of_add'
#print axioms IntDivNN.div_nn
#print axioms IntDivNN.pair_nn
