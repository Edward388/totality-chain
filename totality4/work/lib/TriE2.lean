/-
  lib/TriE2.lean — T46 shared library, cycle 622 (G389): x² coefficient of block upper-triangular matrices.

  Any commutative ring, M (n+m)×(n+m) with zero lower-left block (n ≤ i, j < n ⇒ M i j = 0), shf n M i j = M (n+i) (n+j):
    tr_split   tr_{n+m} M = tr_n M + tr_m (shf n M)
    tri_e2     e₂(M) = e₂(upper left) + tr(upper left)·tr(lower right) + e₂(lower right)     (upper-right block arbitrary)
  Lean 4 core only, no axioms.
-/
import lib.CycDet

namespace LibTriE2
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibCharQuad LibDsumPow LibE2Dsum

variable {R : Type} (K : CRing R)

def shf (n : Nat) (M : Nat → Nat → R) : Nat → Nat → R := fun i j => M (n + i) (n + j)

theorem tr_split (n m : Nat) (M : Nat → Nat → R) :
    trace (toSemi K) (n + m) M = K.add (trace (toSemi K) n M) (trace (toSemi K) m (shf n M)) :=
  split_nm K n m _

/-- **e₂(block upper triangular) = e₂(A) + trA·trC + e₂(C).** -/
theorem tri_e2 (m : Nat) : ∀ (n : Nat) (M : Nat → Nat → R), (∀ i j, n ≤ i → j < n → M i j = K.zero) →
    e2 K (n + m) M = K.add (K.add (e2 K n M) (K.mul (trace (toSemi K) n M) (trace (toSemi K) m (shf n M)))) (e2 K m (shf n M))
  | 0, M, _ => by
    rw [Nat.zero_add]
    refine Eq.trans (e2_ext K m _ (shf 0 M) (fun i j _ _ => by show M i j = M (0 + i) (0 + j); rw [Nat.zero_add, Nat.zero_add])) ?_
    show _ = K.add (K.add K.zero (K.mul K.zero _)) _
    lib_ring
  | n + 1, M, hz => by
    rw [Nat.succ_add]
    show K.add (K.add (e2 K (n + m) (sh M)) (K.mul (M 0 0) (trace (toSemi K) (n + m) (sh M))))
        (K.neg (sum (toSemi K) (fun t => K.mul (M 0 (t + 1)) (M (t + 1) 0)) (rng (n + m))))
      = K.add (K.add (K.add (K.add (e2 K n (sh M)) (K.mul (M 0 0) (trace (toSemi K) n (sh M))))
          (K.neg (sum (toSemi K) (fun t => K.mul (M 0 (t + 1)) (M (t + 1) 0)) (rng n))))
          (K.mul (trace (toSemi K) (n + 1) M) (trace (toSemi K) m (shf (n + 1) M)))) (e2 K m (shf (n + 1) M))
    have hz' : ∀ i j, n ≤ i → j < n → sh M i j = K.zero := fun i j hi hj => hz _ _ (Nat.succ_le_succ hi) (Nat.succ_lt_succ hj)
    have hs : ∀ i j, i < m → j < m → shf n (sh M) i j = shf (n + 1) M i j := fun i j _ _ => by
      show M (n + i + 1) (n + j + 1) = M (n + 1 + i) (n + 1 + j); rw [Nat.succ_add, Nat.succ_add]
    rw [tri_e2 m n (sh M) hz', tr_split K n m (sh M), e2_ext K m _ _ hs, tr_ext K m _ _ hs, split_nm]
    have h0 : sum (toSemi K) (fun t => K.mul (M 0 (n + t + 1)) (M (n + t + 1) 0)) (rng m) = K.zero := by
      refine Eq.trans (sum_ext (toSemi K) _ (fun _ => K.zero) (fun t => by
        rw [hz (n + t + 1) 0 (Nat.succ_le_succ (Nat.le_add_right n t)) (Nat.succ_pos n)]
        show K.mul _ K.zero = K.zero; generalize M 0 (n + t + 1) = u; lib_ring) _) ?_
      exact sum_zero (toSemi K) _
    rw [h0, show trace (toSemi K) (n + 1) M = K.add (M 0 0) (trace (toSemi K) n (sh M)) from LibDetKernel.sum_split0 K n _]
    generalize e2 K n (sh M) = E; generalize trace (toSemi K) n (sh M) = T
    generalize trace (toSemi K) m (shf (n + 1) M) = b; generalize e2 K m (shf (n + 1) M) = f
    generalize sum (toSemi K) (fun t => K.mul (M 0 (t + 1)) (M (t + 1) 0)) (rng n) = S; generalize M 0 0 = a
    lib_ring

end LibTriE2

#print axioms LibTriE2.tri_e2

#print axioms LibTriE2.tr_split
