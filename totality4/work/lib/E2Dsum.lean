/-
  lib/E2Dsum.lean — T46 shared library, cycle 619 (G357): e₂ of a direct sum (exact form, no division by 2).

  Any commutative ring, A n×n, B m×m:
    e2_ext      equal entries within range give equal e₂
    sh_dsum     sh(A ⊕_{n+1} B) = (sh A) ⊕_n B   (entrywise)
    e2_dsum     e₂(A⊕B) = e₂A + trA·trB + e₂B
  Lean 4 core only, no axioms.
-/
import lib.E2RS

namespace LibE2Dsum
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibEulerSum LibCharQuad LibDsumPow

variable {R : Type} (K : CRing R)

theorem tr_ext (n : Nat) (M M' : Nat → Nat → R) (h : ∀ i j, i < n → j < n → M i j = M' i j) :
    trace (toSemi K) n M = trace (toSemi K) n M' :=
  sum_ext_mem (toSemi K) _ _ _ (fun i hi => h i i (LibBinom.mem_rng hi) (LibBinom.mem_rng hi))

theorem e2_ext : ∀ (n : Nat) (M M' : Nat → Nat → R), (∀ i j, i < n → j < n → M i j = M' i j) → e2 K n M = e2 K n M'
  | 0, _, _, _ => rfl
  | n + 1, M, M', h => by
    show K.add (K.add (e2 K n (sh M)) (K.mul (M 0 0) (trace (toSemi K) n (sh M))))
        (K.neg (sum (toSemi K) (fun t => K.mul (M 0 (t + 1)) (M (t + 1) 0)) (rng n)))
      = K.add (K.add (e2 K n (sh M')) (K.mul (M' 0 0) (trace (toSemi K) n (sh M'))))
        (K.neg (sum (toSemi K) (fun t => K.mul (M' 0 (t + 1)) (M' (t + 1) 0)) (rng n)))
    have hs : ∀ i j, i < n → j < n → sh M i j = sh M' i j := fun i j hi hj => h _ _ (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj)
    rw [e2_ext n (sh M) (sh M') hs, tr_ext K n _ _ hs, h 0 0 (Nat.succ_pos n) (Nat.succ_pos n),
      sum_ext_mem (toSemi K) (fun t => K.mul (M 0 (t + 1)) (M (t + 1) 0)) (fun t => K.mul (M' 0 (t + 1)) (M' (t + 1) 0)) (rng n)
        (fun t ht => by
          have htl : t + 1 < n + 1 := Nat.succ_lt_succ (LibBinom.mem_rng ht)
          show K.mul (M 0 (t + 1)) (M (t + 1) 0) = K.mul (M' 0 (t + 1)) (M' (t + 1) 0)
          rw [h 0 (t + 1) (Nat.succ_pos n) htl, h (t + 1) 0 htl (Nat.succ_pos n)])]

theorem sh_dsum (A B : Nat → Nat → R) (n i j : Nat) : sh (dsum K A B (n + 1)) i j = dsum K (sh A) B n i j := by
  show cond (Nat.blt i n) (cond (Nat.blt j n) (A (i + 1) (j + 1)) K.zero) (cond (Nat.blt j n) K.zero (B (i + 1 - (n + 1)) (j + 1 - (n + 1))))
    = cond (Nat.blt i n) (cond (Nat.blt j n) (A (i + 1) (j + 1)) K.zero) (cond (Nat.blt j n) K.zero (B (i - n) (j - n)))
  rw [Nat.succ_sub_succ, Nat.succ_sub_succ]

theorem cross_sum (A B : Nat → Nat → R) (n m : Nat) :
    sum (toSemi K) (fun t => K.mul (dsum K A B (n + 1) 0 (t + 1)) (dsum K A B (n + 1) (t + 1) 0)) (rng (n + m))
      = sum (toSemi K) (fun t => K.mul (A 0 (t + 1)) (A (t + 1) 0)) (rng n) := by
  rw [split_nm]
  have hz : sum (toSemi K) (fun t => K.mul (dsum K A B (n + 1) 0 (n + t + 1)) (dsum K A B (n + 1) (n + t + 1) 0)) (rng m) = K.zero := by
    refine Eq.trans (sum_ext (toSemi K) _ (fun _ => K.zero) (fun t => by
      show K.mul (cond (Nat.blt 0 (n + 1)) (cond (Nat.blt (n + t + 1) (n + 1)) _ K.zero) _) _ = K.zero
      rw [LibDetAlt.blt_true (Nat.succ_pos n), LibDetAlt.blt_false (Nat.succ_le_succ (Nat.le_add_right n t))]
      show K.mul K.zero _ = K.zero
      exact DetChain.zero_mul' K _) _) ?_
    exact sum_zero (toSemi K) _
  rw [hz]
  refine Eq.trans (congrArg (fun z => K.add z K.zero) (sum_ext_mem (toSemi K) _ (fun t => K.mul (A 0 (t + 1)) (A (t + 1) 0)) _ (fun t ht => by
    have htl : t + 1 < n + 1 := Nat.succ_lt_succ (LibBinom.mem_rng ht)
    show K.mul (dsum K A B (n + 1) 0 (t + 1)) (dsum K A B (n + 1) (t + 1) 0) = _
    rw [dsum_lo K A B (n + 1) 0 (t + 1) (Nat.succ_pos n) htl, dsum_lo K A B (n + 1) (t + 1) 0 htl (Nat.succ_pos n)]))) ?_
  generalize sum (toSemi K) (fun t => K.mul (A 0 (t + 1)) (A (t + 1) 0)) (rng n) = S
  lib_ring

/-- **e₂(A⊕B) = e₂A + trA·trB + e₂B.** -/
theorem e2_dsum (m : Nat) (B : Nat → Nat → R) : ∀ (n : Nat) (A : Nat → Nat → R),
    e2 K (n + m) (dsum K A B n)
      = K.add (K.add (e2 K n A) (K.mul (trace (toSemi K) n A) (trace (toSemi K) m B))) (e2 K m B)
  | 0, A => by
    rw [Nat.zero_add]
    refine Eq.trans (e2_ext K m _ B (fun i j _ _ => rfl)) ?_
    show _ = K.add (K.add K.zero (K.mul K.zero (trace (toSemi K) m B))) (e2 K m B)
    lib_ring
  | n + 1, A => by
    rw [Nat.succ_add]
    show K.add (K.add (e2 K (n + m) (sh (dsum K A B (n + 1)))) (K.mul (dsum K A B (n + 1) 0 0) (trace (toSemi K) (n + m) (sh (dsum K A B (n + 1))))))
        (K.neg (sum (toSemi K) (fun t => K.mul (dsum K A B (n + 1) 0 (t + 1)) (dsum K A B (n + 1) (t + 1) 0)) (rng (n + m))))
      = K.add (K.add (K.add (K.add (e2 K n (sh A)) (K.mul (A 0 0) (trace (toSemi K) n (sh A))))
          (K.neg (sum (toSemi K) (fun t => K.mul (A 0 (t + 1)) (A (t + 1) 0)) (rng n))))
          (K.mul (trace (toSemi K) (n + 1) A) (trace (toSemi K) m B))) (e2 K m B)
    rw [e2_ext K (n + m) _ _ (fun i j _ _ => sh_dsum K A B n i j), tr_ext K (n + m) _ _ (fun i j _ _ => sh_dsum K A B n i j),
      e2_dsum m B n (sh A), tr_dsum, cross_sum,
      dsum_lo K A B (n + 1) 0 0 (Nat.succ_pos n) (Nat.succ_pos n),
      show trace (toSemi K) (n + 1) A = K.add (A 0 0) (trace (toSemi K) n (sh A)) from LibDetKernel.sum_split0 K n _]
    generalize e2 K n (sh A) = E; generalize trace (toSemi K) n (sh A) = T
    generalize sum (toSemi K) (fun t => K.mul (A 0 (t + 1)) (A (t + 1) 0)) (rng n) = S
    generalize trace (toSemi K) m B = b; generalize e2 K m B = f; generalize A 0 0 = a
    lib_ring

end LibE2Dsum

#print axioms LibE2Dsum.e2_ext
#print axioms LibE2Dsum.sh_dsum
#print axioms LibE2Dsum.e2_dsum

#print axioms LibE2Dsum.tr_ext
#print axioms LibE2Dsum.cross_sum
