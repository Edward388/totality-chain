/-
  lib/acc/AccSig3AndOr.lean — T46 shared library, P vs NP cell 5' (round 1086, the dense AND-of-OR formula).
  k big clauses (bigs), the i-th with variable indices read from the input block [i m W, (i+1) m W), together with
  not v_0 and the units v_1..v_K (fAnd): CNF truth splits over appends (cnf_app), every big clause true forces a 1 in
  its block (bigs_true), and the index-nonzero assignment satisfies all of them when every block has a 1 (bigs_of).
  So fAnd is satisfiable exactly when every block of m W input bits contains a 1 (sat_andor): SAT on this template is
  AND_k of OR_(mW).
    bigs, fAnd (definitions); cnf_app, bigs_true, bigs_of, sat_andor
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSig3OrSat
namespace LibAccSig3AndOr
set_option autoImplicit false
open LibAccCoEdCnf (Lit litT clT cnfT)
open LibAccSig3OrSat (bigC unitsP aOr and_l and_r big_true big_of units_true)

/-- k big clauses, the i-th on the input bits [i m W, (i+1) m W). -/
def bigs (x : Nat → Bool) (W m : Nat) : Nat → List (List Lit)
  | 0 => []
  | k + 1 => bigs x W m k ++ [bigC x W (k * (m * W)) m]

/-- the dense AND-of-OR formula. -/
def fAnd (x : Nat → Bool) (W m k K : Nat) : List (List Lit) := bigs x W m k ++ ([(false, (0, 0))] :: unitsP 1 K)

theorem cnf_app (α : Nat × Nat → Bool) : ∀ A B : List (List Lit), cnfT α (A ++ B) = (cnfT α A && cnfT α B)
  | [], _ => rfl
  | c :: A, B => by
    show (clT α c && cnfT α (A ++ B)) = ((clT α c && cnfT α A) && cnfT α B)
    rw [cnf_app α A B]
    cases clT α c <;> rfl

theorem bigs_true (x : Nat → Bool) (W m : Nat) (α : Nat × Nat → Bool) (h0 : α (0, 0) = false) :
    ∀ k, cnfT α (bigs x W m k) = true → ∀ i, i < k → ∃ j, i * (m * W) ≤ j ∧ j < i * (m * W) + m * W ∧ x j = true
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | k + 1, h, i, hi => by
    rw [bigs, cnf_app] at h
    match Nat.lt_or_ge i k with
    | .inl l => exact bigs_true x W m α h0 k (and_l h) i l
    | .inr g =>
      have e : i = k := Nat.le_antisymm (Nat.le_of_lt_succ hi) g
      rw [e]
      have hc : clT α (bigC x W (k * (m * W)) m) = true := and_l (and_r h)
      match big_true x W α h0 m (k * (m * W)) hc with
      | ⟨j, h1, h2, h3⟩ => exact ⟨j, h1, h2, h3⟩

theorem bigs_of (x : Nat → Bool) (W m : Nat) :
    ∀ k, (∀ i, i < k → ∃ j, i * (m * W) ≤ j ∧ j < i * (m * W) + m * W ∧ x j = true) → cnfT aOr (bigs x W m k) = true
  | 0, _ => rfl
  | k + 1, h => by
    rw [bigs, cnf_app, bigs_of x W m k (fun i hi => h i (Nat.lt_succ_of_lt hi))]
    match h k (Nat.lt_succ_self k) with
    | ⟨j, h1, h2, h3⟩ =>
      show (clT aOr (bigC x W (k * (m * W)) m) && true) = true
      rw [big_of x W m (k * (m * W)) j h1 h2 h3]
      rfl

/-- **The dense AND-of-OR formula is satisfiable exactly when every block of m W input bits has a 1.** -/
theorem sat_andor (x : Nat → Bool) (W m k K : Nat) :
    ((∃ α, cnfT α (fAnd x W m k K) = true) → ∀ i, i < k → ∃ j, i * (m * W) ≤ j ∧ j < i * (m * W) + m * W ∧ x j = true) ∧
    ((∀ i, i < k → ∃ j, i * (m * W) ≤ j ∧ j < i * (m * W) + m * W ∧ x j = true) → ∃ α, cnfT α (fAnd x W m k K) = true) := by
  refine ⟨fun ⟨α, h⟩ => ?_, fun h => ⟨aOr, ?_⟩⟩
  · rw [fAnd, cnf_app] at h
    have hu := and_l (and_r h)
    have h0 : α (0, 0) = false := by
      have q : (litT α (false, (0, 0)) || false) = true := hu
      cases e : α (0, 0) with
      | false => rfl
      | true =>
        have q2 : litT α (false, (0, 0)) = false := by show (!α (0, 0)) = false; rw [e]; rfl
        rw [q2] at q; exact absurd q (fun z => Bool.noConfusion z)
    exact bigs_true x W m α h0 k (and_l h)
  · rw [fAnd, cnf_app, bigs_of x W m k h]
    show ((!LibAccHadAgree.bitN 0 || false) && cnfT aOr (unitsP 1 K)) = true
    rw [units_true K 1 (Nat.succ_pos 0)]
    rfl

end LibAccSig3AndOr

#print axioms LibAccSig3AndOr.cnf_app
#print axioms LibAccSig3AndOr.bigs_true
#print axioms LibAccSig3AndOr.bigs_of
#print axioms LibAccSig3AndOr.sat_andor
