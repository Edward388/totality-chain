/-
  lib/acc/AccSig3OrSat.lean — T46 shared library, P vs NP cell 5' (round 1071, the dense OR formula).
  The CNF fOr x W m K: one big clause of m literals v_(b_i), b_i = the W input bits from i W (bigC), the unit clause
  not v_0 and the units v_1, ..., v_K (unitsP). It is satisfiable exactly when one of the first m W input bits is 1
  (sat_or): a satisfying assignment has v_0 false, so a true literal has index b_i != 0, which has a true bit
  (vb_ne, big_true); conversely v |-> (index != 0) satisfies it (aOr, units_true, big_of).
    bigC, unitsP, fOr, aOr (definitions); and_l, and_r, vb_ne, big_true, units_true, big_of, sat_or
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccIdxFill
namespace LibAccSig3OrSat
set_option autoImplicit false
open LibAccCoEdCnf (Lit litT clT cnfT)
open LibAccHadAgree (bitN)
open LibAccIdxFill (vb blk vb_pos)

/-- the big clause: m literals, the i-th with index = the W input bits from j0 + i W. -/
def bigC (x : Nat → Bool) (W : Nat) : Nat → Nat → List Lit
  | _, 0 => []
  | j0, m + 1 => (true, (0, vb (blk x j0 W))) :: bigC x W (j0 + W) m

/-- unit clauses v_k for k = k0, ..., k0 + c - 1. -/
def unitsP : Nat → Nat → List (List Lit)
  | _, 0 => []
  | k0, c + 1 => [(true, (0, k0))] :: unitsP (k0 + 1) c

/-- the dense OR formula: big clause, not v_0, and v_1 ... v_K. -/
def fOr (x : Nat → Bool) (W m K : Nat) : List (List Lit) :=
  bigC x W 0 m :: ([(false, (0, 0))] :: unitsP 1 K)

theorem and_l {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a
  · exact absurd h (fun z => Bool.noConfusion z)
  · rfl

theorem and_r {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a
  · exact absurd h (fun z => Bool.noConfusion z)
  · exact h

/-- a nonzero value has a true bit (decidable search). -/
theorem vb_ne (x : Nat → Bool) : ∀ W j0, vb (blk x j0 W) ≠ 0 → ∃ k, k < W ∧ x (j0 + k) = true
  | 0, _, h => absurd rfl h
  | W + 1, j0, h => by
    cases e : x j0 with
    | true => exact ⟨0, Nat.succ_pos W, e⟩
    | false =>
      have h' : vb (blk x (j0 + 1) W) ≠ 0 := fun z => h (by
        show LibAccIdxFill.bv1 (x j0) + 2 * vb (blk x (j0 + 1) W) = 0
        rw [e, z]; rfl)
      match vb_ne x W (j0 + 1) h' with
      | ⟨k, hk, hx⟩ => exact ⟨k + 1, Nat.succ_lt_succ hk, by rw [show j0 + (k + 1) = j0 + 1 + k by lib_nat]; exact hx⟩

theorem big_true (x : Nat → Bool) (W : Nat) (α : Nat × Nat → Bool) (h0 : α (0, 0) = false) :
    ∀ m j0, clT α (bigC x W j0 m) = true → ∃ j, j0 ≤ j ∧ j < j0 + m * W ∧ x j = true
  | 0, _, h => absurd h (fun z => Bool.noConfusion z)
  | m + 1, j0, h => by
    cases e : α (0, vb (blk x j0 W)) with
    | true =>
      have hne : vb (blk x j0 W) ≠ 0 := fun z => by rw [z, h0] at e; exact Bool.noConfusion e
      match vb_ne x W j0 hne with
      | ⟨k, hk, hx⟩ =>
        refine ⟨j0 + k, Nat.le_add_right _ _, ?_, hx⟩
        have e2 : j0 + (m + 1) * W = j0 + W + m * W := by lib_nat
        rw [e2]
        exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk j0) (Nat.le_add_right _ _)
    | false =>
      have h' : clT α (bigC x W (j0 + W) m) = true := by
        have q : (litT α (true, (0, vb (blk x j0 W))) || clT α (bigC x W (j0 + W) m)) = true := h
        have q2 : litT α (true, (0, vb (blk x j0 W))) = false := e
        rw [q2] at q; exact q
      match big_true x W α h0 m (j0 + W) h' with
      | ⟨j, h1, h2, h3⟩ =>
        refine ⟨j, Nat.le_trans (Nat.le_add_right _ _) h1, ?_, h3⟩
        have e2 : j0 + (m + 1) * W = j0 + W + m * W := by lib_nat
        rw [e2]; exact h2

/-- the assignment: v true iff its index is nonzero. -/
def aOr (v : Nat × Nat) : Bool := bitN v.2

theorem units_true : ∀ c k0, 0 < k0 → cnfT aOr (unitsP k0 c) = true
  | 0, _, _ => rfl
  | c + 1, k0, hk => by
    show ((bitN k0 || false) && cnfT aOr (unitsP (k0 + 1) c)) = true
    rw [units_true c (k0 + 1) (Nat.succ_pos _)]
    cases k0 with
    | zero => exact absurd hk (Nat.lt_irrefl 0)
    | succ k => rfl

theorem big_of (x : Nat → Bool) (W : Nat) : ∀ m j0 j, j0 ≤ j → j < j0 + m * W → x j = true →
    clT aOr (bigC x W j0 m) = true
  | 0, j0, j, h1, h2, _ => by
    rw [Nat.zero_mul, Nat.add_zero] at h2; exact absurd (Nat.lt_of_lt_of_le h2 h1) (Nat.lt_irrefl _)
  | m + 1, j0, j, h1, h2, h3 => by
    match Nat.le.dest h1 with
    | ⟨k, hk⟩ =>
      match Nat.lt_or_ge k W with
      | .inl l =>
        have hb := vb_pos x W j0 k l (by rw [hk]; exact h3)
        show (bitN (vb (blk x j0 W)) || clT aOr (bigC x W (j0 + W) m)) = true
        cases e : vb (blk x j0 W) with
        | zero => exact absurd e hb
        | succ q => rfl
      | .inr g =>
        have ih := big_of x W m (j0 + W) j (by rw [← hk]; exact Nat.add_le_add_left g j0) (by
          have e2 : j0 + (m + 1) * W = j0 + W + m * W := by lib_nat
          rw [← e2]; exact h2) h3
        show (bitN (vb (blk x j0 W)) || clT aOr (bigC x W (j0 + W) m)) = true
        rw [ih]; cases bitN (vb (blk x j0 W)) <;> rfl

/-- **The dense formula is satisfiable exactly when one of the first m W input bits is 1.** -/
theorem sat_or (x : Nat → Bool) (W m K : Nat) :
    ((∃ α, cnfT α (fOr x W m K) = true) → ∃ j, j < m * W ∧ x j = true) ∧
    ((∃ j, j < m * W ∧ x j = true) → ∃ α, cnfT α (fOr x W m K) = true) := by
  refine ⟨fun ⟨α, h⟩ => ?_, fun ⟨j, hj, hx⟩ => ⟨aOr, ?_⟩⟩
  · have hb := and_l h
    have hu := and_l (and_r h)
    have h0 : α (0, 0) = false := by
      have q : (litT α (false, (0, 0)) || false) = true := hu
      cases e : α (0, 0) with
      | false => rfl
      | true =>
        have q2 : litT α (false, (0, 0)) = false := by show (!α (0, 0)) = false; rw [e]; rfl
        rw [q2] at q; exact absurd q (fun z => Bool.noConfusion z)
    match big_true x W α h0 m 0 hb with
    | ⟨j, _, h2, h3⟩ => exact ⟨j, by rw [Nat.zero_add] at h2; exact h2, h3⟩
  · show (clT aOr (bigC x W 0 m) && ((!bitN 0 || false) && cnfT aOr (unitsP 1 K))) = true
    rw [big_of x W m 0 j (Nat.zero_le j) (by rw [Nat.zero_add]; exact hj) hx, units_true K 1 (Nat.succ_pos 0)]
    rfl

end LibAccSig3OrSat

#print axioms LibAccSig3OrSat.and_l
#print axioms LibAccSig3OrSat.and_r
#print axioms LibAccSig3OrSat.vb_ne
#print axioms LibAccSig3OrSat.big_true
#print axioms LibAccSig3OrSat.units_true
#print axioms LibAccSig3OrSat.big_of
#print axioms LibAccSig3OrSat.sat_or
