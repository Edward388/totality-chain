/-
  lib/E5DsumMain.lean — T46 shared library, cycle 652 (G450): x⁵ coefficient of a direct sum.

    Q4_ext, e5_ext   equal entries within range ⇒ equal
    e5_dsum          e5(A⊕B) = e5A + e4A trB + e3A e2B + e2A e3B + trA e4B + e5B
  Lean 4 core only, no axioms.
-/
import lib.E5Dsum

namespace LibE5DsumMain
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibEulerSum LibCharQuad LibDsumPow LibE2Dsum LibE3Rec LibE3Dsum LibE4Rec LibE4Dsum LibPermRows LibPermRows4 LibE5Rec LibE5Dsum LibD3Rows

variable {R : Type} (K : CRing R)

theorem Q4_ext (n t : Nat) (ht : t < n) (M M' : Nat → Nat → R) (h : ∀ i j, i < n + 1 → j < n + 1 → M i j = M' i j) :
    Q4 K M n t = Q4 K M' n t := by
  unfold Q4
  apply sum_ext_mem (toSemi K); intro r hr
  apply sum_ext_mem (toSemi K); intro s hs
  apply sum_ext_mem (toSemi K); intro u hu
  have hr' := Nat.succ_lt_succ (LibBinom.mem_rng hr); have hs' := Nat.succ_lt_succ (LibBinom.mem_rng hs)
  have hu' := Nat.succ_lt_succ (LibBinom.mem_rng hu); have ht' := Nat.succ_lt_succ ht; have h0 := Nat.succ_pos n
  unfold q4 d4 d3; dsimp only
  rw [h (t + 1) 0 ht' h0, h (t + 1) (r + 1) ht' hr', h (t + 1) (s + 1) ht' hs', h (t + 1) (u + 1) ht' hu',
    h (r + 1) 0 hr' h0, h (r + 1) (r + 1) hr' hr', h (r + 1) (s + 1) hr' hs', h (r + 1) (u + 1) hr' hu',
    h (s + 1) 0 hs' h0, h (s + 1) (r + 1) hs' hr', h (s + 1) (s + 1) hs' hs', h (s + 1) (u + 1) hs' hu',
    h (u + 1) 0 hu' h0, h (u + 1) (r + 1) hu' hr', h (u + 1) (s + 1) hu' hs', h (u + 1) (u + 1) hu' hu']

theorem e5_ext : ∀ (n : Nat) (M M' : Nat → Nat → R), (∀ i j, i < n → j < n → M i j = M' i j) → e5 K n M = e5 K n M'
  | 0, _, _, _ => rfl
  | n + 1, M, M', h => by
    have hs : ∀ i j, i < n → j < n → sh M i j = sh M' i j := fun i j hi hj => h _ _ (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj)
    show K.add (K.add (e5 K n (sh M)) (K.mul (M 0 0) (e4 K n (sh M)))) (K.neg (sum (toSemi K) (fun t => K.mul (M 0 (t + 1)) (Q4 K M n t)) (rng n)))
      = K.add (K.add (e5 K n (sh M')) (K.mul (M' 0 0) (e4 K n (sh M')))) (K.neg (sum (toSemi K) (fun t => K.mul (M' 0 (t + 1)) (Q4 K M' n t)) (rng n)))
    rw [e5_ext n (sh M) (sh M') hs, e4_ext K n _ _ hs, h 0 0 (Nat.succ_pos n) (Nat.succ_pos n),
      sum_ext_mem (toSemi K) (fun t => K.mul (M 0 (t + 1)) (Q4 K M n t)) (fun t => K.mul (M' 0 (t + 1)) (Q4 K M' n t)) _ (fun t ht => by
        have ht' := LibBinom.mem_rng ht
        rw [h 0 (t + 1) (Nat.succ_pos n) (Nat.succ_lt_succ ht'), Q4_ext K n t ht' M M' h])]

/-- **e5(A⊕B) = e5A + e4A·trB + e3A·e2B + e2A·e3B + trA·e4B + e5B.** -/
theorem e5_dsum (m : Nat) (B : Nat → Nat → R) : ∀ (n : Nat) (A : Nat → Nat → R),
    e5 K (n + m) (dsum K A B n)
      = K.add (K.add (K.add (K.add (K.add (e5 K n A) (K.mul (e4 K n A) (trace (toSemi K) m B))) (K.mul (e3 K n A) (e2 K m B)))
          (K.mul (e2 K n A) (e3 K m B))) (K.mul (trace (toSemi K) n A) (e4 K m B))) (e5 K m B)
  | 0, A => by
    rw [Nat.zero_add]
    refine Eq.trans (e5_ext K m _ B (fun i j _ _ => rfl)) ?_
    show _ = K.add (K.add (K.add (K.add (K.add K.zero (K.mul K.zero _)) (K.mul K.zero _)) (K.mul K.zero _)) (K.mul K.zero _)) _
    lib_ring
  | n + 1, A => by
    rw [Nat.succ_add]
    show K.add (K.add (e5 K (n + m) (sh (dsum K A B (n + 1)))) (K.mul (dsum K A B (n + 1) 0 0) (e4 K (n + m) (sh (dsum K A B (n + 1))))))
        (K.neg (sum (toSemi K) (fun t => K.mul (dsum K A B (n + 1) 0 (t + 1)) (Q4 K (dsum K A B (n + 1)) (n + m) t)) (rng (n + m))))
      = K.add (K.add (K.add (K.add (K.add (K.add (K.add (e5 K n (sh A)) (K.mul (A 0 0) (e4 K n (sh A))))
            (K.neg (sum (toSemi K) (fun t => K.mul (A 0 (t + 1)) (Q4 K A n t)) (rng n))))
          (K.mul (K.add (K.add (e4 K n (sh A)) (K.mul (A 0 0) (e3 K n (sh A))))
            (K.neg (sum (toSemi K) (fun t => K.mul (A 0 (t + 1)) (Q3 K A n t)) (rng n)))) (trace (toSemi K) m B)))
          (K.mul (K.add (K.add (e3 K n (sh A)) (K.mul (A 0 0) (e2 K n (sh A))))
            (K.neg (sum (toSemi K) (fun t => K.mul (A 0 (t + 1))
              (K.add (K.mul (A (t + 1) 0) (trace (toSemi K) n (sh A)))
                (K.neg (sum (toSemi K) (fun r => K.mul (A (t + 1) (r + 1)) (A (r + 1) 0)) (rng n))))) (rng n)))) (e2 K m B)))
          (K.mul (K.add (K.add (e2 K n (sh A)) (K.mul (A 0 0) (trace (toSemi K) n (sh A))))
            (K.neg (sum (toSemi K) (fun t => K.mul (A 0 (t + 1)) (A (t + 1) 0)) (rng n)))) (e3 K m B)))
          (K.mul (trace (toSemi K) (n + 1) A) (e4 K m B))) (e5 K m B)
    rw [e5_ext K (n + m) _ _ (fun i j _ _ => sh_dsum K A B n i j), e4_ext K (n + m) _ _ (fun i j _ _ => sh_dsum K A B n i j),
      e5_dsum m B n (sh A), e4_dsum K m B n (sh A), split_nm, dsum_lo K A B (n + 1) 0 0 (Nat.succ_pos n) (Nat.succ_pos n),
      show trace (toSemi K) (n + 1) A = K.add (A 0 0) (trace (toSemi K) n (sh A)) from LibDetKernel.sum_split0 K n _]
    have hz : sum (toSemi K) (fun t => K.mul (dsum K A B (n + 1) 0 (n + t + 1)) (Q4 K (dsum K A B (n + 1)) (n + m) (n + t))) (rng m) = K.zero := by
      refine Eq.trans (sum_ext (toSemi K) _ (fun _ => K.zero) (fun t => by rw [dsum_0hi]; exact DetChain.zero_mul' K _) _) ?_
      exact sum_zero (toSemi K) _
    rw [hz]
    have hlo : sum (toSemi K) (fun t => K.mul (dsum K A B (n + 1) 0 (t + 1)) (Q4 K (dsum K A B (n + 1)) (n + m) t)) (rng n)
        = K.add (K.add (K.add (sum (toSemi K) (fun t => K.mul (A 0 (t + 1)) (Q4 K A n t)) (rng n))
            (K.mul (trace (toSemi K) m B) (sum (toSemi K) (fun t => K.mul (A 0 (t + 1)) (Q3 K A n t)) (rng n))))
            (K.mul (e2 K m B) (sum (toSemi K) (fun t => K.mul (A 0 (t + 1))
              (K.add (K.mul (A (t + 1) 0) (trace (toSemi K) n (sh A)))
                (K.neg (sum (toSemi K) (fun r => K.mul (A (t + 1) (r + 1)) (A (r + 1) 0)) (rng n))))) (rng n))))
            (K.mul (e3 K m B) (sum (toSemi K) (fun t => K.mul (A 0 (t + 1)) (A (t + 1) 0)) (rng n))) := by
      refine Eq.trans (sum_ext_mem (toSemi K) _ (fun t => K.add (K.add (K.add (K.mul (A 0 (t + 1)) (Q4 K A n t))
          (K.mul (trace (toSemi K) m B) (K.mul (A 0 (t + 1)) (Q3 K A n t))))
          (K.mul (e2 K m B) (K.mul (A 0 (t + 1)) (K.add (K.mul (A (t + 1) 0) (trace (toSemi K) n (sh A)))
                (K.neg (sum (toSemi K) (fun r => K.mul (A (t + 1) (r + 1)) (A (r + 1) 0)) (rng n)))))))
          (K.mul (e3 K m B) (K.mul (A 0 (t + 1)) (A (t + 1) 0)))) _ (fun t ht => by
        have ht' := LibBinom.mem_rng ht
        rw [dsum_lo K A B (n + 1) 0 (t + 1) (Nat.succ_pos n) (Nat.succ_lt_succ ht'), Q4_dsum K A B n m t ht']
        generalize Q4 K A n t = Qv; generalize Q3 K A n t = Pv; generalize trace (toSemi K) m B = b; generalize e2 K m B = f; generalize e3 K m B = g
        generalize K.add (K.mul (A (t + 1) 0) (trace (toSemi K) n (sh A))) (K.neg (sum (toSemi K) (fun r => K.mul (A (t + 1) (r + 1)) (A (r + 1) 0)) (rng n))) = Yv
        generalize A 0 (t + 1) = bb; generalize A (t + 1) 0 = cc
        lib_ring)) ?_
      refine (LibSum.sum_add (toSemi K) _ _ _).trans ?_
      refine congr (congrArg K.add ((LibSum.sum_add (toSemi K) _ _ _).trans (congr (congrArg K.add
        ((LibSum.sum_add (toSemi K) _ _ _).trans (congr (congrArg K.add rfl) (mul_sum (toSemi K) _ _ _).symm))) (mul_sum (toSemi K) _ _ _).symm))) ?_
      exact (mul_sum (toSemi K) _ _ _).symm
    rw [hlo]
    generalize sum (toSemi K) (fun t => K.mul (A 0 (t + 1)) (Q4 K A n t)) (rng n) = S4
    generalize sum (toSemi K) (fun t => K.mul (A 0 (t + 1)) (Q3 K A n t)) (rng n) = S3
    generalize sum (toSemi K) (fun t => K.mul (A 0 (t + 1))
              (K.add (K.mul (A (t + 1) 0) (trace (toSemi K) n (sh A)))
                (K.neg (sum (toSemi K) (fun r => K.mul (A (t + 1) (r + 1)) (A (r + 1) 0)) (rng n))))) (rng n) = Y
    generalize sum (toSemi K) (fun t => K.mul (A 0 (t + 1)) (A (t + 1) 0)) (rng n) = s
    generalize e5 K n (sh A) = E5; generalize e4 K n (sh A) = E4; generalize e3 K n (sh A) = E3; generalize e2 K n (sh A) = E2
    generalize trace (toSemi K) n (sh A) = T
    generalize trace (toSemi K) m B = b; generalize e2 K m B = f; generalize e3 K m B = g; generalize e4 K m B = hh; generalize e5 K m B = kk
    generalize A 0 0 = a
    show K.add (K.add _ _) (K.neg (K.add (K.add (K.add (K.add S4 (K.mul b S3)) (K.mul f Y)) (K.mul g s)) K.zero)) = _
    lib_ring

end LibE5DsumMain

#print axioms LibE5DsumMain.e5_ext
#print axioms LibE5DsumMain.e5_dsum

#print axioms LibE5DsumMain.Q4_ext
