/-
  lib/ShiftDet.lean — T46 shared library, cycle 615 (G359b-3): determinant of a shifted identity matrix with one row replaced.

  Any commutative ring, minor I (i+1) (n×n, i < n) is the "shifted identity matrix" whose row i is 0:
    shift_det   det_n(setRow (minor I (i+1)) i v) = (−1)^i v₀
  (Together with DqRows.dq_zero_row: used to compute the linear coefficient of the j ≥ 1 terms in the first-row expansion.)
  Lean 4 core only, no axioms.
-/
import lib.DetPoly

namespace LibShiftDet
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibDetDep LibCharLin

variable {R : Type} (K : CRing R)

theorem entry_shift (i r c : Nat) :
    minor (idM K) (i + 2) (r + 1) (cond (Nat.blt c 1) c (c + 1)) = minor (idM K) (i + 1) r c := by
  cases c with
  | zero => show idM K (r + 2) 0 = idM K (r + 1) 0; rw [idM_succ_zero, idM_succ_zero]
  | succ c' =>
    show idM K (r + 2) (cond (Nat.blt c' i) (c' + 2) (c' + 3)) = idM K (r + 1) (cond (Nat.blt c' i) (c' + 1) (c' + 2))
    cases Nat.blt c' i
    · exact idM_succ K (r + 1) (c' + 2)
    · exact idM_succ K (r + 1) (c' + 1)

/-- **det(setRow (minor I (i+1)) i v) = (−1)^i v₀.** -/
theorem shift_det : ∀ (i n : Nat) (v : Nat → R), i < n →
    det K n (setRow (minor (idM K) (i + 1)) i v) = K.mul (sg K i) (v 0)
  | _, 0, _, h => absurd h (Nat.not_lt_zero _)
  | 0, n' + 1, v, _ => by
    show sum (toSemi K) (fun k => K.mul (K.mul (sg K k) (v k)) (det K n' (minor (setRow (minor (idM K) 1) 0 v) k))) (rng (n' + 1)) = _
    rw [LibDetKernel.sum_split0]
    have hz : sum (toSemi K) (fun k => K.mul (K.mul (sg K (k + 1)) (v (k + 1))) (det K n' (minor (setRow (minor (idM K) 1) 0 v) (k + 1)))) (rng n') = K.zero := by
      refine Eq.trans (sum_ext_mem (toSemi K) _ (fun _ => K.zero) _ (fun k hk => by
        have hn : 0 < n' := Nat.lt_of_le_of_lt (Nat.zero_le k) (LibBinom.mem_rng hk)
        rw [LibDqId.det_col0 K n' (minor (setRow (minor (idM K) 1) 0 v) (k + 1)) hn (fun r => by
          show idM K (r + 1 + 1) (cond (Nat.blt (cond (Nat.blt 0 (k + 1)) 0 1) 1) (cond (Nat.blt 0 (k + 1)) 0 1) (cond (Nat.blt 0 (k + 1)) 0 1 + 1)) = K.zero
          rw [LibDetAlt.blt_true (Nat.succ_pos k)]
          exact idM_succ_zero K (r + 1))]
        generalize sg K (k + 1) = s; generalize v (k + 1) = a; lib_ring)) ?_
      exact sum_zero (toSemi K) _
    have h1 : det K n' (minor (setRow (minor (idM K) 1) 0 v) 0) = K.one :=
      (det_ext K n' _ (idM K) (fun r c _ _ => by
        show idM K (r + 1 + 1) (c + 1 + 1) = idM K r c
        rw [idM_succ, idM_succ])).trans (det_ident K n')
    rw [hz, h1]
    show K.add (K.mul (K.mul K.one (v 0)) K.one) K.zero = K.mul K.one (v 0)
    lib_ring
  | i + 1, n' + 1, v, h => by
    show sum (toSemi K) (fun k => K.mul (K.mul (sg K k) (setRow (minor (idM K) (i + 2)) (i + 1) v 0 k))
        (det K n' (minor (setRow (minor (idM K) (i + 2)) (i + 1) v) k))) (rng (n' + 1)) = _
    have hrow : ∀ k, setRow (minor (idM K) (i + 2)) (i + 1) v 0 k = indK (toSemi K) (decide (k = 1)) := by
      intro k
      show idM K 1 (cond (Nat.blt k (i + 2)) k (k + 1)) = _
      cases k with
      | zero => rfl
      | succ k' =>
        cases k' with
        | zero => show idM K 1 (cond (Nat.blt 1 (i + 2)) 1 2) = _; rw [LibDetAlt.blt_true (Nat.succ_lt_succ (Nat.succ_pos i))]; rfl
        | succ k'' =>
          show idM K 1 (cond (Nat.blt (k'' + 2) (i + 2)) (k'' + 2) (k'' + 3)) = indK (toSemi K) (decide (k'' + 2 = 1))
          rw [decide_eq_false (fun e => Nat.noConfusion (Nat.succ.inj e))]
          cases Nat.blt (k'' + 2) (i + 2)
          · exact (idM_succ K 0 (k'' + 2)).trans (by show indK (toSemi K) (decide (0 = k'' + 2)) = _; rw [decide_eq_false (fun e => Nat.noConfusion e)])
          · exact (idM_succ K 0 (k'' + 1)).trans (by show indK (toSemi K) (decide (0 = k'' + 1)) = _; rw [decide_eq_false (fun e => Nat.noConfusion e)])
    have hn : 1 < n' + 1 := Nat.lt_of_le_of_lt (Nat.succ_le_succ (Nat.zero_le i)) h
    refine Eq.trans (sum_ext (toSemi K) _ (fun k => K.mul (indK (toSemi K) (decide (k = 1)))
        (K.mul (sg K k) (det K n' (minor (setRow (minor (idM K) (i + 2)) (i + 1) v) k)))) (fun k => by
      rw [hrow k]; generalize indK (toSemi K) (decide (k = 1)) = d; generalize sg K k = s; lib_ring) _) ?_
    rw [LibDetKernel.pick_rng K (n' + 1) 1 hn]
    have hm : det K n' (minor (setRow (minor (idM K) (i + 2)) (i + 1) v) 1)
        = det K n' (setRow (minor (idM K) (i + 1)) i (fun c => v (cond (Nat.blt c 1) c (c + 1)))) :=
      det_ext K n' _ _ (fun r c _ _ => by
        show cond (Nat.beq r i) (v (cond (Nat.blt c 1) c (c + 1))) (minor (idM K) (i + 2) (r + 1) (cond (Nat.blt c 1) c (c + 1)))
          = cond (Nat.beq r i) (v (cond (Nat.blt c 1) c (c + 1))) (minor (idM K) (i + 1) r c)
        rw [entry_shift])
    rw [hm, shift_det i n' _ (Nat.lt_of_succ_lt_succ h)]
    show K.mul (K.mul K.one (K.neg K.one)) (K.mul (sg K i) (v 0)) = K.mul (K.mul (sg K i) (K.neg K.one)) (v 0)
    generalize sg K i = s; lib_ring

end LibShiftDet

#print axioms LibShiftDet.shift_det

#print axioms LibShiftDet.entry_shift
