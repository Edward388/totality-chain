/-
  lib/E3Dsum.lean — T46 shared library, cycle 618 (G377): x³ coefficient of a direct sum (exact form).

  Any commutative ring, A n×n, B m×m (e3 = E3Rec.e3, e2 = CharQuad.e2):
    e3_ext      equal entries within range ⇒ equal e3
    cross3      first row/column lie only in the A block
    e3_dsum     e3(A⊕B) = e3A + e2A·trB + trA·e2B + e3B          (hence c₃(A⊕B) has the same form)
  Lean 4 core only, no axioms.
-/
import lib.NewtonGen3

namespace LibE3Dsum
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibEulerSum LibCharQuad LibDsumPow LibE2Dsum LibE3Rec

variable {R : Type} (K : CRing R)

theorem e3_ext : ∀ (n : Nat) (M M' : Nat → Nat → R), (∀ i j, i < n → j < n → M i j = M' i j) → e3 K n M = e3 K n M'
  | 0, _, _, _ => rfl
  | n + 1, M, M', h => by
    have hs : ∀ i j, i < n → j < n → sh M i j = sh M' i j := fun i j hi hj => h _ _ (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj)
    have h0 : ∀ t, t < n → M 0 (t + 1) = M' 0 (t + 1) := fun t ht => h _ _ (Nat.succ_pos n) (Nat.succ_lt_succ ht)
    have h0' : ∀ t, t < n → M (t + 1) 0 = M' (t + 1) 0 := fun t ht => h _ _ (Nat.succ_lt_succ ht) (Nat.succ_pos n)
    show K.add (K.add (e3 K n (sh M)) (K.mul (M 0 0) (e2 K n (sh M))))
        (K.neg (sum (toSemi K) (fun t => K.mul (M 0 (t + 1))
          (K.add (K.mul (M (t + 1) 0) (trace (toSemi K) n (sh M)))
            (K.neg (sum (toSemi K) (fun r => K.mul (M (t + 1) (r + 1)) (M (r + 1) 0)) (rng n))))) (rng n)))
      = K.add (K.add (e3 K n (sh M')) (K.mul (M' 0 0) (e2 K n (sh M'))))
        (K.neg (sum (toSemi K) (fun t => K.mul (M' 0 (t + 1))
          (K.add (K.mul (M' (t + 1) 0) (trace (toSemi K) n (sh M')))
            (K.neg (sum (toSemi K) (fun r => K.mul (M' (t + 1) (r + 1)) (M' (r + 1) 0)) (rng n))))) (rng n)))
    rw [e3_ext n (sh M) (sh M') hs, e2_ext K n _ _ hs, tr_ext K n _ _ hs, h 0 0 (Nat.succ_pos n) (Nat.succ_pos n),
      sum_ext_mem (toSemi K) (fun t => K.mul (M 0 (t + 1))
          (K.add (K.mul (M (t + 1) 0) (trace (toSemi K) n (sh M')))
            (K.neg (sum (toSemi K) (fun r => K.mul (M (t + 1) (r + 1)) (M (r + 1) 0)) (rng n))))) (fun t => K.mul (M' 0 (t + 1))
          (K.add (K.mul (M' (t + 1) 0) (trace (toSemi K) n (sh M')))
            (K.neg (sum (toSemi K) (fun r => K.mul (M' (t + 1) (r + 1)) (M' (r + 1) 0)) (rng n))))) (rng n) (fun t ht => by
        have ht' := LibBinom.mem_rng ht
        show K.mul (M 0 (t + 1)) _ = K.mul (M' 0 (t + 1)) _
        rw [h0 t ht', h0' t ht', sum_ext_mem (toSemi K) _ (fun r => K.mul (M' (t + 1) (r + 1)) (M' (r + 1) 0)) _ (fun r hr => by
          have hr' := LibBinom.mem_rng hr
          show K.mul (M (t + 1) (r + 1)) (M (r + 1) 0) = _
          rw [h (t + 1) (r + 1) (Nat.succ_lt_succ ht') (Nat.succ_lt_succ hr'), h0' r hr'])])]

theorem dsum_0hi (A B : Nat → Nat → R) (n t : Nat) : dsum K A B (n + 1) 0 (n + t + 1) = K.zero := by
  show cond (Nat.blt 0 (n + 1)) (cond (Nat.blt (n + t + 1) (n + 1)) _ K.zero) _ = K.zero
  rw [LibDetAlt.blt_true (Nat.succ_pos n), LibDetAlt.blt_false (Nat.succ_le_succ (Nat.le_add_right n t))]; rfl

theorem dsum_lohi' (A B : Nat → Nat → R) (n t r : Nat) (ht : t < n) : dsum K A B (n + 1) (t + 1) (n + r + 1) = K.zero := by
  show cond (Nat.blt (t + 1) (n + 1)) (cond (Nat.blt (n + r + 1) (n + 1)) _ K.zero) _ = K.zero
  rw [LibDetAlt.blt_true (Nat.succ_lt_succ ht), LibDetAlt.blt_false (Nat.succ_le_succ (Nat.le_add_right n r))]; rfl

theorem cross3 (A B : Nat → Nat → R) (n m : Nat) (X : R) :
    sum (toSemi K) (fun t => K.mul (dsum K A B (n + 1) 0 (t + 1))
      (K.add (K.mul (dsum K A B (n + 1) (t + 1) 0) X)
        (K.neg (sum (toSemi K) (fun r => K.mul (dsum K A B (n + 1) (t + 1) (r + 1)) (dsum K A B (n + 1) (r + 1) 0)) (rng (n + m)))))) (rng (n + m))
      = sum (toSemi K) (fun t => K.mul (A 0 (t + 1))
          (K.add (K.mul (A (t + 1) 0) X) (K.neg (sum (toSemi K) (fun r => K.mul (A (t + 1) (r + 1)) (A (r + 1) 0)) (rng n))))) (rng n) := by
  rw [split_nm]
  have hz : sum (toSemi K) (fun t => K.mul (dsum K A B (n + 1) 0 (n + t + 1))
      (K.add (K.mul (dsum K A B (n + 1) (n + t + 1) 0) X)
        (K.neg (sum (toSemi K) (fun r => K.mul (dsum K A B (n + 1) (n + t + 1) (r + 1)) (dsum K A B (n + 1) (r + 1) 0)) (rng (n + m)))))) (rng m) = K.zero := by
    refine Eq.trans (sum_ext (toSemi K) _ (fun _ => K.zero) (fun t => by rw [dsum_0hi]; exact DetChain.zero_mul' K _) _) ?_
    exact sum_zero (toSemi K) _
  rw [hz]
  refine Eq.trans (congrArg (fun z => K.add z K.zero) (sum_ext_mem (toSemi K) _ (fun t => K.mul (A 0 (t + 1))
      (K.add (K.mul (A (t + 1) 0) X) (K.neg (sum (toSemi K) (fun r => K.mul (A (t + 1) (r + 1)) (A (r + 1) 0)) (rng n))))) _ (fun t ht => by
    have htl : t + 1 < n + 1 := Nat.succ_lt_succ (LibBinom.mem_rng ht)
    show K.mul (dsum K A B (n + 1) 0 (t + 1)) _ = _
    rw [dsum_lo K A B (n + 1) 0 (t + 1) (Nat.succ_pos n) htl, dsum_lo K A B (n + 1) (t + 1) 0 htl (Nat.succ_pos n), split_nm]
    have hz2 : sum (toSemi K) (fun r => K.mul (dsum K A B (n + 1) (t + 1) (n + r + 1)) (dsum K A B (n + 1) (n + r + 1) 0)) (rng m) = K.zero := by
      refine Eq.trans (sum_ext (toSemi K) _ (fun _ => K.zero) (fun r => by rw [dsum_lohi' K A B n t r (LibBinom.mem_rng ht)]; exact DetChain.zero_mul' K _) _) ?_
      exact sum_zero (toSemi K) _
    rw [hz2, sum_ext_mem (toSemi K) _ (fun r => K.mul (A (t + 1) (r + 1)) (A (r + 1) 0)) (rng n) (fun r hr => by
      have hrl : r + 1 < n + 1 := Nat.succ_lt_succ (LibBinom.mem_rng hr)
      show K.mul (dsum K A B (n + 1) (t + 1) (r + 1)) (dsum K A B (n + 1) (r + 1) 0) = _
      rw [dsum_lo K A B (n + 1) (t + 1) (r + 1) htl hrl, dsum_lo K A B (n + 1) (r + 1) 0 hrl (Nat.succ_pos n)])]
    generalize sum (toSemi K) (fun r => K.mul (A (t + 1) (r + 1)) (A (r + 1) 0)) (rng n) = S
    show K.mul (A 0 (t + 1)) (K.add (K.mul (A (t + 1) 0) X) (K.neg (K.add S K.zero))) = _
    generalize A 0 (t + 1) = b; generalize A (t + 1) 0 = c; lib_ring))) ?_
  generalize sum (toSemi K) _ (rng n) = S
  lib_ring

theorem split_X (A : Nat → Nat → R) (n : Nat) (X Y : R) :
    sum (toSemi K) (fun t => K.mul (A 0 (t + 1))
        (K.add (K.mul (A (t + 1) 0) (K.add X Y)) (K.neg (sum (toSemi K) (fun r => K.mul (A (t + 1) (r + 1)) (A (r + 1) 0)) (rng n))))) (rng n)
      = K.add (sum (toSemi K) (fun t => K.mul (A 0 (t + 1))
          (K.add (K.mul (A (t + 1) 0) X) (K.neg (sum (toSemi K) (fun r => K.mul (A (t + 1) (r + 1)) (A (r + 1) 0)) (rng n))))) (rng n))
          (K.mul Y (sum (toSemi K) (fun t => K.mul (A 0 (t + 1)) (A (t + 1) 0)) (rng n))) := by
  refine Eq.trans (sum_ext (toSemi K) _ (fun t => K.add (K.mul (A 0 (t + 1))
          (K.add (K.mul (A (t + 1) 0) X) (K.neg (sum (toSemi K) (fun r => K.mul (A (t + 1) (r + 1)) (A (r + 1) 0)) (rng n)))))
        (K.mul Y (K.mul (A 0 (t + 1)) (A (t + 1) 0)))) (fun t => by
    generalize sum (toSemi K) (fun r => K.mul (A (t + 1) (r + 1)) (A (r + 1) 0)) (rng n) = S
    generalize A 0 (t + 1) = b; generalize A (t + 1) 0 = c; lib_ring) _) ?_
  refine (LibSum.sum_add (toSemi K) _ _ _).trans ?_
  exact congrArg (K.add _) (mul_sum (toSemi K) Y _ _).symm

/-- **e3(A⊕B) = e3A + e2A·trB + trA·e2B + e3B.** -/
theorem e3_dsum (m : Nat) (B : Nat → Nat → R) : ∀ (n : Nat) (A : Nat → Nat → R),
    e3 K (n + m) (dsum K A B n)
      = K.add (K.add (K.add (e3 K n A) (K.mul (e2 K n A) (trace (toSemi K) m B))) (K.mul (trace (toSemi K) n A) (e2 K m B))) (e3 K m B)
  | 0, A => by
    rw [Nat.zero_add]
    refine Eq.trans (e3_ext K m _ B (fun i j _ _ => rfl)) ?_
    show _ = K.add (K.add (K.add K.zero (K.mul K.zero (trace (toSemi K) m B))) (K.mul K.zero (e2 K m B))) (e3 K m B)
    lib_ring
  | n + 1, A => by
    rw [Nat.succ_add]
    show K.add (K.add (e3 K (n + m) (sh (dsum K A B (n + 1)))) (K.mul (dsum K A B (n + 1) 0 0) (e2 K (n + m) (sh (dsum K A B (n + 1))))))
        (K.neg (sum (toSemi K) (fun t => K.mul (dsum K A B (n + 1) 0 (t + 1))
          (K.add (K.mul (dsum K A B (n + 1) (t + 1) 0) (trace (toSemi K) (n + m) (sh (dsum K A B (n + 1)))))
            (K.neg (sum (toSemi K) (fun r => K.mul (dsum K A B (n + 1) (t + 1) (r + 1)) (dsum K A B (n + 1) (r + 1) 0)) (rng (n + m)))))) (rng (n + m))))
      = K.add (K.add (K.add (K.add (K.add (e3 K n (sh A)) (K.mul (A 0 0) (e2 K n (sh A))))
          (K.neg (sum (toSemi K) (fun t => K.mul (A 0 (t + 1))
            (K.add (K.mul (A (t + 1) 0) (trace (toSemi K) n (sh A)))
              (K.neg (sum (toSemi K) (fun r => K.mul (A (t + 1) (r + 1)) (A (r + 1) 0)) (rng n))))) (rng n))))
          (K.mul (K.add (K.add (e2 K n (sh A)) (K.mul (A 0 0) (trace (toSemi K) n (sh A))))
            (K.neg (sum (toSemi K) (fun t => K.mul (A 0 (t + 1)) (A (t + 1) 0)) (rng n)))) (trace (toSemi K) m B)))
          (K.mul (trace (toSemi K) (n + 1) A) (e2 K m B))) (e3 K m B)
    rw [e3_ext K (n + m) _ _ (fun i j _ _ => sh_dsum K A B n i j), e2_ext K (n + m) _ _ (fun i j _ _ => sh_dsum K A B n i j),
      tr_ext K (n + m) _ _ (fun i j _ _ => sh_dsum K A B n i j), e3_dsum m B n (sh A), e2_dsum K m B n (sh A), tr_dsum,
      cross3, split_X, dsum_lo K A B (n + 1) 0 0 (Nat.succ_pos n) (Nat.succ_pos n),
      show trace (toSemi K) (n + 1) A = K.add (A 0 0) (trace (toSemi K) n (sh A)) from LibDetKernel.sum_split0 K n _]
    generalize sum (toSemi K) (fun t => K.mul (A 0 (t + 1))
        (K.add (K.mul (A (t + 1) 0) (trace (toSemi K) n (sh A))) (K.neg (sum (toSemi K) (fun r => K.mul (A (t + 1) (r + 1)) (A (r + 1) 0)) (rng n))))) (rng n) = Y
    generalize sum (toSemi K) (fun t => K.mul (A 0 (t + 1)) (A (t + 1) 0)) (rng n) = s
    generalize e3 K n (sh A) = E3; generalize e2 K n (sh A) = E2; generalize trace (toSemi K) n (sh A) = T
    generalize trace (toSemi K) m B = b; generalize e2 K m B = f; generalize e3 K m B = g; generalize A 0 0 = a
    lib_ring

end LibE3Dsum

#print axioms LibE3Dsum.e3_dsum

#print axioms LibE3Dsum.e3_ext
#print axioms LibE3Dsum.dsum_0hi
#print axioms LibE3Dsum.dsum_lohi'
#print axioms LibE3Dsum.cross3
#print axioms LibE3Dsum.split_X
