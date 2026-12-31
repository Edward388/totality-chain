/-
  lib/TriE3.lean — T46 shared library, cycle 623 (G390): x³ coefficient of block upper-triangular matrices.

  Any commutative ring, M (n+m)², lower-left block 0:
    tri_e3   e3(M) = e3(A) + e2(A)·trC + trA·e2(C) + e3(C)     (A = upper-left n², C = shf n M)
  Lean 4 core only, no axioms.
-/
import lib.TriE2

namespace LibTriE3
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibCharQuad LibDsumPow LibE2Dsum LibE3Rec LibE3Dsum LibTriE2

variable {R : Type} (K : CRing R)

theorem inner_split (n m : Nat) (M : Nat → Nat → R) (hz : ∀ i j, n + 1 ≤ i → j < n + 1 → M i j = K.zero) (t : Nat) :
    sum (toSemi K) (fun r => K.mul (M (t + 1) (r + 1)) (M (r + 1) 0)) (rng (n + m))
      = sum (toSemi K) (fun r => K.mul (M (t + 1) (r + 1)) (M (r + 1) 0)) (rng n) := by
  rw [split_nm]
  have h0 : sum (toSemi K) (fun r => K.mul (M (t + 1) (n + r + 1)) (M (n + r + 1) 0)) (rng m) = K.zero := by
    refine Eq.trans (sum_ext (toSemi K) _ (fun _ => K.zero) (fun r => by
      rw [hz (n + r + 1) 0 (Nat.succ_le_succ (Nat.le_add_right n r)) (Nat.succ_pos n)]
      show K.mul _ K.zero = K.zero; generalize M (t + 1) (n + r + 1) = u; lib_ring) _) ?_
    exact sum_zero (toSemi K) _
  rw [h0]; generalize sum (toSemi K) _ (rng n) = S; lib_ring

theorem outer_split (n m : Nat) (M : Nat → Nat → R) (hz : ∀ i j, n + 1 ≤ i → j < n + 1 → M i j = K.zero) (X : R) :
    sum (toSemi K) (fun t => K.mul (M 0 (t + 1))
      (K.add (K.mul (M (t + 1) 0) X) (K.neg (sum (toSemi K) (fun r => K.mul (M (t + 1) (r + 1)) (M (r + 1) 0)) (rng (n + m)))))) (rng (n + m))
      = sum (toSemi K) (fun t => K.mul (M 0 (t + 1))
          (K.add (K.mul (M (t + 1) 0) X) (K.neg (sum (toSemi K) (fun r => K.mul (M (t + 1) (r + 1)) (M (r + 1) 0)) (rng n))))) (rng n) := by
  rw [split_nm]
  have h0 : sum (toSemi K) (fun t => K.mul (M 0 (n + t + 1))
      (K.add (K.mul (M (n + t + 1) 0) X) (K.neg (sum (toSemi K) (fun r => K.mul (M (n + t + 1) (r + 1)) (M (r + 1) 0)) (rng (n + m)))))) (rng m) = K.zero := by
    refine Eq.trans (sum_ext (toSemi K) _ (fun _ => K.zero) (fun t => by
      rw [inner_split K n m M hz]
      have hin : sum (toSemi K) (fun r => K.mul (M (n + t + 1) (r + 1)) (M (r + 1) 0)) (rng n) = K.zero := by
        refine Eq.trans (sum_ext_mem (toSemi K) _ (fun _ => K.zero) _ (fun r hr => by
          rw [hz (n + t + 1) (r + 1) (Nat.succ_le_succ (Nat.le_add_right n t)) (Nat.succ_lt_succ (LibBinom.mem_rng hr))]
          exact DetChain.zero_mul' K _)) ?_
        exact sum_zero (toSemi K) _
      rw [hin, hz (n + t + 1) 0 (Nat.succ_le_succ (Nat.le_add_right n t)) (Nat.succ_pos n)]
      generalize M 0 (n + t + 1) = u; lib_ring) _) ?_
    exact sum_zero (toSemi K) _
  rw [h0]
  refine Eq.trans (congrArg (fun z => K.add z K.zero) (sum_ext (toSemi K) _ _ (fun t => by rw [inner_split K n m M hz]) _)) ?_
  generalize sum (toSemi K) _ (rng n) = S; lib_ring

/-- **e3(block upper triangular) = e3A + e2A·trC + trA·e2C + e3C.** -/
theorem tri_e3 (m : Nat) : ∀ (n : Nat) (M : Nat → Nat → R), (∀ i j, n ≤ i → j < n → M i j = K.zero) →
    e3 K (n + m) M
      = K.add (K.add (K.add (e3 K n M) (K.mul (e2 K n M) (trace (toSemi K) m (shf n M)))) (K.mul (trace (toSemi K) n M) (e2 K m (shf n M)))) (e3 K m (shf n M))
  | 0, M, _ => by
    rw [Nat.zero_add]
    refine Eq.trans (e3_ext K m _ (shf 0 M) (fun i j _ _ => by show M i j = M (0 + i) (0 + j); rw [Nat.zero_add, Nat.zero_add])) ?_
    show _ = K.add (K.add (K.add K.zero (K.mul K.zero _)) (K.mul K.zero _)) _
    lib_ring
  | n + 1, M, hz => by
    rw [Nat.succ_add]
    show K.add (K.add (e3 K (n + m) (sh M)) (K.mul (M 0 0) (e2 K (n + m) (sh M))))
        (K.neg (sum (toSemi K) (fun t => K.mul (M 0 (t + 1))
          (K.add (K.mul (M (t + 1) 0) (trace (toSemi K) (n + m) (sh M)))
            (K.neg (sum (toSemi K) (fun r => K.mul (M (t + 1) (r + 1)) (M (r + 1) 0)) (rng (n + m)))))) (rng (n + m))))
      = K.add (K.add (K.add (K.add (K.add (e3 K n (sh M)) (K.mul (M 0 0) (e2 K n (sh M))))
          (K.neg (sum (toSemi K) (fun t => K.mul (M 0 (t + 1))
            (K.add (K.mul (M (t + 1) 0) (trace (toSemi K) n (sh M)))
              (K.neg (sum (toSemi K) (fun r => K.mul (M (t + 1) (r + 1)) (M (r + 1) 0)) (rng n))))) (rng n))))
          (K.mul (K.add (K.add (e2 K n (sh M)) (K.mul (M 0 0) (trace (toSemi K) n (sh M))))
            (K.neg (sum (toSemi K) (fun t => K.mul (M 0 (t + 1)) (M (t + 1) 0)) (rng n)))) (trace (toSemi K) m (shf (n + 1) M))))
          (K.mul (trace (toSemi K) (n + 1) M) (e2 K m (shf (n + 1) M)))) (e3 K m (shf (n + 1) M))
    have hz' : ∀ i j, n ≤ i → j < n → sh M i j = K.zero := fun i j hi hj => hz _ _ (Nat.succ_le_succ hi) (Nat.succ_lt_succ hj)
    have hs : ∀ i j, i < m → j < m → shf n (sh M) i j = shf (n + 1) M i j := fun i j _ _ => by
      show M (n + i + 1) (n + j + 1) = M (n + 1 + i) (n + 1 + j); rw [Nat.succ_add, Nat.succ_add]
    rw [tri_e3 m n (sh M) hz', tri_e2 K m n (sh M) hz', tr_split K n m (sh M), e3_ext K m _ _ hs, e2_ext K m _ _ hs, tr_ext K m _ _ hs,
      outer_split K n m M hz, split_X K M n,
      show trace (toSemi K) (n + 1) M = K.add (M 0 0) (trace (toSemi K) n (sh M)) from LibDetKernel.sum_split0 K n _]
    generalize sum (toSemi K) (fun t => K.mul (M 0 (t + 1))
        (K.add (K.mul (M (t + 1) 0) (trace (toSemi K) n (sh M))) (K.neg (sum (toSemi K) (fun r => K.mul (M (t + 1) (r + 1)) (M (r + 1) 0)) (rng n))))) (rng n) = Y
    generalize sum (toSemi K) (fun t => K.mul (M 0 (t + 1)) (M (t + 1) 0)) (rng n) = s
    generalize e3 K n (sh M) = E3; generalize e2 K n (sh M) = E2; generalize trace (toSemi K) n (sh M) = T
    generalize trace (toSemi K) m (shf (n + 1) M) = b; generalize e2 K m (shf (n + 1) M) = f; generalize e3 K m (shf (n + 1) M) = g
    generalize M 0 0 = a
    lib_ring

end LibTriE3

#print axioms LibTriE3.tri_e3

#print axioms LibTriE3.inner_split
#print axioms LibTriE3.outer_split
