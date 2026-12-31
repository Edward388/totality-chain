/-
  lib/CircPerm.lean — T46 shared library, cycle 724 (G614): cyclic permutation matrix and its determinant.

    nxt n i      i + 1 (0 if i + 1 = n)
    Cn n         C i j = [j = nxt n i]
    C_tp         C_n = (moveR (n−1) I)ᵀ   (within size)
    det_C        det C_n = (−1)^{n−1}
  Lean 4 core only, no axioms.
-/
import lib.FermatExp
import lib.TriCH

namespace LibCircPerm
open DetChain LibRing LibDet LibRowSubsets LibUnitRow

variable {R : Type} (K : CRing R)

def nxt (n i : Nat) : Nat := cond (Nat.beq (i + 1) n) 0 (i + 1)

def Cn (n : Nat) : Nat → Nat → R := fun i j => LibLegSum.indK (LibSum.toSemi K) (decide (j = nxt n i))

theorem nxt_le (n' i : Nat) (hi : i < n' + 1) : nxt (n' + 1) i ≤ n' := by
  unfold nxt
  cases Nat.decEq i n' with
  | isTrue e => subst e; rw [beq_self]; exact Nat.zero_le _
  | isFalse e => rw [LibUnitRow.beq_ne (fun h => e (Nat.succ.inj h))]; exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) e

theorem C_tp (n' : Nat) (i j : Nat) (hi : i < n' + 1) :
    Cn K (n' + 1) i j = tp (moveR n' (idM K)) i j := by
  show LibLegSum.indK (LibSum.toSemi K) (decide (j = nxt (n' + 1) i)) = moveR n' (idM K) j i
  cases j with
  | zero =>
    rw [moveR_zero]
    cases Nat.decEq i n' with
    | isTrue e =>
      subst e
      have : nxt (i + 1) i = 0 := by unfold nxt; rw [beq_self]; rfl
      rw [this, LibPrincMinor.idM_eq]; rfl
    | isFalse e =>
      have hlt : i < n' := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) e
      have : nxt (n' + 1) i = i + 1 := by unfold nxt; rw [LibUnitRow.beq_ne (fun h => e (Nat.succ.inj h))]; rfl
      rw [this, LibPrincMinor.idM_ne K (fun h => e h.symm)]
      exact (by rw [decide_eq_false (fun h => Nat.noConfusion h)]; rfl)
  | succ j =>
    rw [moveR_succ]
    cases Nat.lt_or_ge j n' with
    | inl hj =>
      rw [blt_true hj]
      cases Nat.decEq i n' with
      | isTrue e =>
        subst e
        have : nxt (i + 1) i = 0 := by unfold nxt; rw [beq_self]; rfl
        rw [this, LibPrincMinor.idM_ne K (fun h => Nat.lt_irrefl i (by rw [h] at hj; exact hj))]
        exact (by rw [decide_eq_false (fun h => Nat.noConfusion h)]; rfl)
      | isFalse e =>
        have : nxt (n' + 1) i = i + 1 := by unfold nxt; rw [LibUnitRow.beq_ne (fun h => e (Nat.succ.inj h))]; rfl
        rw [this]
        cases Nat.decEq j i with
        | isTrue e2 => subst e2; rw [LibPrincMinor.idM_eq, decide_eq_true rfl]; rfl
        | isFalse e2 =>
          rw [LibPrincMinor.idM_ne K e2, decide_eq_false (fun h => e2 (Nat.succ.inj h))]; rfl
    | inr hj =>
      rw [blt_false hj]
      show _ = LibDet.idM K (j + 1) i
      rw [LibPrincMinor.idM_ne K (fun h => Nat.not_lt_of_le (Nat.le_trans (Nat.succ_le_succ hj) (Nat.le_of_eq h)) hi),
        decide_eq_false (fun (h : j + 1 = nxt (n' + 1) i) => Nat.not_succ_le_self n' (Nat.le_trans (Nat.succ_le_succ hj) (Nat.le_trans (Nat.le_of_eq h) (nxt_le n' i hi))))]
      rfl

/-- **det C_n = (−1)^{n−1}.** -/
theorem det_C (n' : Nat) : det K (n' + 1) (Cn K (n' + 1)) = sg K n' := by
  rw [det_ext K (n' + 1) _ (tp (moveR n' (idM K))) (fun i j hi _ => C_tp K n' i j hi), det_tp, det_moveR K (n' + 1) n' _ (Nat.lt_succ_self n'),
    det_ident]
  generalize sg K n' = s; lib_ring

end LibCircPerm

#print axioms LibCircPerm.C_tp
#print axioms LibCircPerm.det_C

#print axioms LibCircPerm.nxt_le
