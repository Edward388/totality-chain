/-
  lib/DetBlock.lean — T46 shared library, cycle 347 (G23): determinant of a block upper triangular matrix.

    det_block    M_{ij} = 0 (n ≤ i < n+m, j < n) ⇒ det (n+m) M = det n M · det m (M_{n+i, n+j})
  (Induction on n via first-column expansion (DetCol): rows j > n have first column 0, and cminor is again block upper triangular.)
  Lean 4 core only, no axioms.
-/
import lib.JacobiNorm

namespace LibDetBlock
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibDetCol

variable {R : Type} (K : CRing R)

/-- **Block upper triangular: det [A B; 0 D] = det A · det D.** -/
theorem det_block (m : Nat) : ∀ (n : Nat) (M : Nat → Nat → R),
    (∀ i j, n ≤ i → i < n + m → j < n → M i j = K.zero) →
    det K (n + m) M = K.mul (det K n M) (det K m (fun i j => M (n + i) (n + j)))
  | 0, M, _ => by
    rw [show 0 + m = m from Nat.zero_add m]
    rw [det_ext K m M (fun i j => M (0 + i) (0 + j)) (fun i j _ _ => by rw [Nat.zero_add, Nat.zero_add])]
    show _ = K.mul K.one _; lib_ring
  | n + 1, M, hM => by
    rw [show n + 1 + m = (n + m) + 1 by lib_nat, det_col_expand K (n + m) M, det_col_expand K n M]
    -- terms with j > n are 0
    rw [show n + m + 1 = (n + 1) + m by lib_nat, rng_add, sum_append (toSemi K), sum_map]
    have hz : sum (toSemi K) (fun a => K.mul (K.mul (sg K (n + 1 + a)) (M (n + 1 + a) 0)) (det K (n + m) (cminor M (n + 1 + a)))) (rng m)
        = K.zero := by
      rw [sum_ext_mem (toSemi K) _ (fun _ => K.mul K.zero K.zero) (rng m) (fun a ha => by
        rw [hM (n + 1 + a) 0 (Nat.le_add_right _ _) (Nat.add_lt_add_left (LibBinom.mem_rng ha) _) (Nat.zero_lt_succ n)]
        show _ = K.mul K.zero K.zero; lib_ring)]
      refine Eq.trans (sum_mul (toSemi K) K.zero (fun _ => K.zero) (rng m)).symm ?_
      show K.mul _ K.zero = K.zero; lib_ring
    rw [hz]
    refine Eq.trans ?_ (sum_mul (toSemi K) _ _ (rng (n + 1))).symm
    show K.add _ K.zero = _
    rw [show ∀ z : R, K.add z K.zero = z from fun z => by lib_ring]
    apply sum_ext_mem (toSemi K); intro j hj
    have hjn : j ≤ n := Nat.le_of_lt_succ (LibBinom.mem_rng hj)
    have ih := det_block m n (cminor M j) (fun i k hi him hk => by
      show M (cond (Nat.blt i j) i (i + 1)) (k + 1) = K.zero
      rw [LibDetAlt.blt_false (Nat.le_trans hjn hi)]
      exact hM (i + 1) (k + 1) (Nat.succ_le_succ hi) (by rw [show n + 1 + m = (n + m) + 1 by lib_nat]; exact Nat.succ_lt_succ him)
        (Nat.succ_lt_succ hk))
    rw [ih]
    have hD : det K m (fun i k => cminor M j (n + i) (n + k)) = det K m (fun i k => M (n + 1 + i) (n + 1 + k)) :=
      det_ext K m _ _ (fun i k _ _ => by
        show M (cond (Nat.blt (n + i) j) (n + i) (n + i + 1)) (n + k + 1) = _
        rw [LibDetAlt.blt_false (Nat.le_trans hjn (Nat.le_add_right n i))]
        rw [show n + i + 1 = n + 1 + i by lib_nat, show n + k + 1 = n + 1 + k by lib_nat]; rfl)
    rw [hD]
    show _ = K.mul (K.mul (K.mul (sg K j) (M j 0)) (det K n (cminor M j))) _
    lib_ring

end LibDetBlock

#print axioms LibDetBlock.det_block
