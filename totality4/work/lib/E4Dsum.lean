/-
  lib/E4Dsum.lean — T46 shared library, cycle 631 (G407): the x⁴ coefficient of a direct sum.

  Any commutative ring, A n×n, B m×m:
    Q3_dsum    t < n: Q3(A⊕B, t) = Q3(A, t) + trB·(A_{t+1,0} tr(sh A) − Σ_r A_{t+1,r+1}A_{r+1,0}) + A_{t+1,0}·e₂B
    e4_dsum    e4(A⊕B) = e4A + e3A·trB + e2A·e2B + trA·e3B + e4B
  Lean 4 core only, no axioms.
-/
import lib.E2Minors

namespace LibE4Dsum
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibEulerSum LibCharQuad LibDsumPow LibE2Dsum LibE3Rec LibE3Dsum LibE4Rec LibPermRows LibE2Minors

variable {R : Type} (K : CRing R) (A B : Nat → Nat → R) (n : Nat)

theorem hlo (a b : Nat) (ha : a < n + 1) (hb : b < n + 1) : dsum K A B (n + 1) a b = A a b := dsum_lo K A B (n + 1) a b ha hb
theorem hhi (i j : Nat) : dsum K A B (n + 1) (n + i + 1) (n + j + 1) = B i j := by
  rw [show n + i + 1 = (n + 1) + i from (Nat.succ_add n i).symm, show n + j + 1 = (n + 1) + j from (Nat.succ_add n j).symm]; exact dsum_hi K A B (n + 1) i j
theorem hlohi (a j : Nat) (ha : a < n + 1) : dsum K A B (n + 1) a (n + j + 1) = K.zero := by
  rw [show n + j + 1 = (n + 1) + j from (Nat.succ_add n j).symm]; exact dsum_lohi K A B (n + 1) a j ha
theorem hhilo (i b : Nat) (hb : b < n + 1) : dsum K A B (n + 1) (n + i + 1) b = K.zero := by
  rw [show n + i + 1 = (n + 1) + i from (Nat.succ_add n i).symm]; exact dsum_hilo K A B (n + 1) i b hb

theorem q_lo (t r s : Nat) (ht : t < n) (hr : r < n) (hs : s < n) : q K (dsum K A B (n + 1)) t r s = q K A t r s := by
  unfold q d3; dsimp only
  have l := fun a b (ha : a < n + 1) (hb : b < n + 1) => hlo K A B n a b ha hb
  rw [l (t + 1) 0 (Nat.succ_lt_succ ht) (Nat.succ_pos n), l (t + 1) (r + 1) (Nat.succ_lt_succ ht) (Nat.succ_lt_succ hr),
    l (t + 1) (s + 1) (Nat.succ_lt_succ ht) (Nat.succ_lt_succ hs), l (r + 1) 0 (Nat.succ_lt_succ hr) (Nat.succ_pos n),
    l (r + 1) (r + 1) (Nat.succ_lt_succ hr) (Nat.succ_lt_succ hr), l (r + 1) (s + 1) (Nat.succ_lt_succ hr) (Nat.succ_lt_succ hs),
    l (s + 1) 0 (Nat.succ_lt_succ hs) (Nat.succ_pos n), l (s + 1) (r + 1) (Nat.succ_lt_succ hs) (Nat.succ_lt_succ hr),
    l (s + 1) (s + 1) (Nat.succ_lt_succ hs) (Nat.succ_lt_succ hs)]

theorem q_mid (t r s : Nat) (ht : t < n) (hr : r < n) :
    q K (dsum K A B (n + 1)) t r (n + s)
      = K.mul (B s s) (K.add (K.mul (A (t + 1) 0) (A (r + 1) (r + 1))) (K.neg (K.mul (A (t + 1) (r + 1)) (A (r + 1) 0)))) := by
  unfold q d3; dsimp only
  have l := fun a b (ha : a < n + 1) (hb : b < n + 1) => hlo K A B n a b ha hb
  rw [l (t + 1) 0 (Nat.succ_lt_succ ht) (Nat.succ_pos n), l (t + 1) (r + 1) (Nat.succ_lt_succ ht) (Nat.succ_lt_succ hr),
    hlohi K A B n (t + 1) s (Nat.succ_lt_succ ht), l (r + 1) 0 (Nat.succ_lt_succ hr) (Nat.succ_pos n),
    l (r + 1) (r + 1) (Nat.succ_lt_succ hr) (Nat.succ_lt_succ hr), hlohi K A B n (r + 1) s (Nat.succ_lt_succ hr),
    hhilo K A B n s 0 (Nat.succ_pos n), hhilo K A B n s (r + 1) (Nat.succ_lt_succ hr), hhi K A B n s s]
  generalize A (t + 1) 0 = a0; generalize A (t + 1) (r + 1) = a1; generalize A (r + 1) 0 = b0; generalize A (r + 1) (r + 1) = b1
  generalize B s s = c; lib_ring

theorem q_hi (t r s : Nat) (ht : t < n) :
    q K (dsum K A B (n + 1)) t (n + r) (n + s) = K.mul (A (t + 1) 0) (m2 K B r s) := by
  unfold q d3 m2; dsimp only
  rw [hlo K A B n (t + 1) 0 (Nat.succ_lt_succ ht) (Nat.succ_pos n), hlohi K A B n (t + 1) r (Nat.succ_lt_succ ht),
    hlohi K A B n (t + 1) s (Nat.succ_lt_succ ht), hhilo K A B n r 0 (Nat.succ_pos n), hhi K A B n r r, hhi K A B n r s,
    hhilo K A B n s 0 (Nat.succ_pos n), hhi K A B n s r, hhi K A B n s s]
  generalize A (t + 1) 0 = a; generalize B r r = x; generalize B r s = y; generalize B s r = z; generalize B s s = w; lib_ring

theorem add_lt_l : ∀ (n a b : Nat), n + a < n + b → a < b
  | 0, a, b, h => by rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | n + 1, a, b, h => by rw [Nat.succ_add, Nat.succ_add] at h; exact add_lt_l n a b (Nat.lt_of_succ_lt_succ h)

theorem add_lt_r : ∀ (n a b : Nat), a < b → n + a < n + b
  | 0, a, b, h => by rw [Nat.zero_add, Nat.zero_add]; exact h
  | n + 1, a, b, h => by rw [Nat.succ_add, Nat.succ_add]; exact Nat.succ_lt_succ (add_lt_r n a b h)

theorem Q3_dsum (m t : Nat) (ht : t < n) :
    Q3 K (dsum K A B (n + 1)) (n + m) t
      = K.add (K.add (Q3 K A n t)
          (K.mul (trace (toSemi K) m B) (K.add (K.mul (A (t + 1) 0) (trace (toSemi K) n (sh A)))
            (K.neg (sum (toSemi K) (fun r => K.mul (A (t + 1) (r + 1)) (A (r + 1) 0)) (rng n))))))
          (K.mul (A (t + 1) 0) (e2 K m B)) := by
  unfold Q3
  rw [split_nm]
  have hlo_part : sum (toSemi K) (fun r => sum (toSemi K) (fun s => K.mul (indK (toSemi K) (decide (r < s))) (q K (dsum K A B (n + 1)) t r s)) (rng (n + m))) (rng n)
      = K.add (sum (toSemi K) (fun r => sum (toSemi K) (fun s => K.mul (indK (toSemi K) (decide (r < s))) (q K A t r s)) (rng n)) (rng n))
          (K.mul (trace (toSemi K) m B) (K.add (K.mul (A (t + 1) 0) (trace (toSemi K) n (sh A)))
            (K.neg (sum (toSemi K) (fun r => K.mul (A (t + 1) (r + 1)) (A (r + 1) 0)) (rng n))))) := by
    refine Eq.trans (sum_ext_mem (toSemi K) _ (fun r => K.add (sum (toSemi K) (fun s => K.mul (indK (toSemi K) (decide (r < s))) (q K A t r s)) (rng n))
        (K.mul (trace (toSemi K) m B) (K.add (K.mul (A (t + 1) 0) (A (r + 1) (r + 1))) (K.neg (K.mul (A (t + 1) (r + 1)) (A (r + 1) 0)))))) _ (fun r hr => by
      have hr' := LibBinom.mem_rng hr
      rw [split_nm]
      refine congr (congrArg K.add (sum_ext_mem (toSemi K) _ _ _ (fun s hs => by rw [q_lo K A B n t r s ht hr' (LibBinom.mem_rng hs)]))) ?_
      refine Eq.trans (sum_ext (toSemi K) _ (fun s => K.mul (B s s) (K.add (K.mul (A (t + 1) 0) (A (r + 1) (r + 1))) (K.neg (K.mul (A (t + 1) (r + 1)) (A (r + 1) 0))))) (fun s => by
        rw [q_mid K A B n t r s ht hr', decide_eq_true (Nat.lt_of_lt_of_le hr' (Nat.le_add_right n s))]
        show K.mul K.one _ = _; generalize K.mul (B s s) _ = z; lib_ring) _) ?_
      exact (LibSum.sum_mul (toSemi K) _ (fun s => B s s) _).symm)) ?_
    refine (LibSum.sum_add (toSemi K) _ _ _).trans (congr (congrArg K.add rfl) ?_)
    refine Eq.trans (mul_sum (toSemi K) _ _ _).symm (congrArg (K.mul _) ?_)
    refine (LibSum.sum_add (toSemi K) _ _ _).trans ?_
    rw [LibSum.sum_neg K]
    exact congr (congrArg K.add (mul_sum (toSemi K) _ _ _).symm) rfl
  have hhi_part : sum (toSemi K) (fun r => sum (toSemi K) (fun s => K.mul (indK (toSemi K) (decide (n + r < s))) (q K (dsum K A B (n + 1)) t (n + r) s)) (rng (n + m))) (rng m)
      = K.mul (A (t + 1) 0) (e2 K m B) := by
    rw [e2_minors K m B]; unfold S2m
    refine Eq.trans ?_ (mul_sum (toSemi K) _ _ _).symm
    apply sum_ext (toSemi K); intro r
    rw [split_nm]
    have hz : sum (toSemi K) (fun s => K.mul (indK (toSemi K) (decide (n + r < s))) (q K (dsum K A B (n + 1)) t (n + r) s)) (rng n) = K.zero := by
      refine Eq.trans (sum_ext_mem (toSemi K) _ (fun _ => K.zero) _ (fun s hs => by
        rw [decide_eq_false (fun h => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_add_right n r) h) (Nat.le_of_lt (LibBinom.mem_rng hs))))]
        exact DetChain.zero_mul' K _)) ?_
      exact sum_zero (toSemi K) _
    rw [hz]
    refine Eq.trans (K.zero_add _) ?_
    refine Eq.trans ?_ (mul_sum (toSemi K) _ _ _).symm
    apply sum_ext (toSemi K); intro s
    rw [q_hi K A B n t r s ht, LibGS.decide_congr (p := n + r < n + s) (q := r < s) (add_lt_l n r s) (add_lt_r n r s)]
    show _ = K.mul (A (t + 1) 0) (K.mul _ _)
    generalize indK (toSemi K) (decide (r < s)) = d; generalize m2 K B r s = x; generalize A (t + 1) 0 = a; lib_ring
  rw [hlo_part, hhi_part]

theorem Q3_ext (n t : Nat) (ht : t < n) (M M' : Nat → Nat → R) (h : ∀ i j, i < n + 1 → j < n + 1 → M i j = M' i j) :
    Q3 K M n t = Q3 K M' n t := by
  unfold Q3
  apply sum_ext_mem (toSemi K); intro r hr
  apply sum_ext_mem (toSemi K); intro s hs
  have hr' := Nat.succ_lt_succ (LibBinom.mem_rng hr); have hs' := Nat.succ_lt_succ (LibBinom.mem_rng hs)
  have ht' := Nat.succ_lt_succ ht; have h0 := Nat.succ_pos n
  unfold q d3; dsimp only
  rw [h (t + 1) 0 ht' h0, h (t + 1) (r + 1) ht' hr', h (t + 1) (s + 1) ht' hs', h (r + 1) 0 hr' h0, h (r + 1) (r + 1) hr' hr',
    h (r + 1) (s + 1) hr' hs', h (s + 1) 0 hs' h0, h (s + 1) (r + 1) hs' hr', h (s + 1) (s + 1) hs' hs']

theorem e4_ext : ∀ (n : Nat) (M M' : Nat → Nat → R), (∀ i j, i < n → j < n → M i j = M' i j) → e4 K n M = e4 K n M'
  | 0, _, _, _ => rfl
  | n + 1, M, M', h => by
    have hs : ∀ i j, i < n → j < n → sh M i j = sh M' i j := fun i j hi hj => h _ _ (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj)
    show K.add (K.add (e4 K n (sh M)) (K.mul (M 0 0) (e3 K n (sh M)))) (K.neg (sum (toSemi K) (fun t => K.mul (M 0 (t + 1)) (Q3 K M n t)) (rng n)))
      = K.add (K.add (e4 K n (sh M')) (K.mul (M' 0 0) (e3 K n (sh M')))) (K.neg (sum (toSemi K) (fun t => K.mul (M' 0 (t + 1)) (Q3 K M' n t)) (rng n)))
    rw [e4_ext n (sh M) (sh M') hs, e3_ext K n _ _ hs, h 0 0 (Nat.succ_pos n) (Nat.succ_pos n),
      sum_ext_mem (toSemi K) (fun t => K.mul (M 0 (t + 1)) (Q3 K M n t)) (fun t => K.mul (M' 0 (t + 1)) (Q3 K M' n t)) _ (fun t ht => by
        have ht' := LibBinom.mem_rng ht
        rw [h 0 (t + 1) (Nat.succ_pos n) (Nat.succ_lt_succ ht'), Q3_ext K n t ht' M M' h])]

/-- **e4(A⊕B) = e4A + e3A·trB + e2A·e2B + trA·e3B + e4B.** -/
theorem e4_dsum (m : Nat) (B : Nat → Nat → R) : ∀ (n : Nat) (A : Nat → Nat → R),
    e4 K (n + m) (dsum K A B n)
      = K.add (K.add (K.add (K.add (e4 K n A) (K.mul (e3 K n A) (trace (toSemi K) m B))) (K.mul (e2 K n A) (e2 K m B)))
          (K.mul (trace (toSemi K) n A) (e3 K m B))) (e4 K m B)
  | 0, A => by
    rw [Nat.zero_add]
    refine Eq.trans (e4_ext K m _ B (fun i j _ _ => rfl)) ?_
    show _ = K.add (K.add (K.add (K.add K.zero (K.mul K.zero _)) (K.mul K.zero _)) (K.mul K.zero _)) _
    lib_ring
  | n + 1, A => by
    rw [Nat.succ_add]
    show K.add (K.add (e4 K (n + m) (sh (dsum K A B (n + 1)))) (K.mul (dsum K A B (n + 1) 0 0) (e3 K (n + m) (sh (dsum K A B (n + 1))))))
        (K.neg (sum (toSemi K) (fun t => K.mul (dsum K A B (n + 1) 0 (t + 1)) (Q3 K (dsum K A B (n + 1)) (n + m) t)) (rng (n + m))))
      = K.add (K.add (K.add (K.add (K.add (K.add (e4 K n (sh A)) (K.mul (A 0 0) (e3 K n (sh A))))
            (K.neg (sum (toSemi K) (fun t => K.mul (A 0 (t + 1)) (Q3 K A n t)) (rng n))))
          (K.mul (K.add (K.add (e3 K n (sh A)) (K.mul (A 0 0) (e2 K n (sh A))))
            (K.neg (sum (toSemi K) (fun t => K.mul (A 0 (t + 1))
              (K.add (K.mul (A (t + 1) 0) (trace (toSemi K) n (sh A)))
                (K.neg (sum (toSemi K) (fun r => K.mul (A (t + 1) (r + 1)) (A (r + 1) 0)) (rng n))))) (rng n)))) (trace (toSemi K) m B)))
          (K.mul (K.add (K.add (e2 K n (sh A)) (K.mul (A 0 0) (trace (toSemi K) n (sh A))))
            (K.neg (sum (toSemi K) (fun t => K.mul (A 0 (t + 1)) (A (t + 1) 0)) (rng n)))) (e2 K m B)))
          (K.mul (trace (toSemi K) (n + 1) A) (e3 K m B))) (e4 K m B)
    rw [e4_ext K (n + m) _ _ (fun i j _ _ => sh_dsum K A B n i j), e3_ext K (n + m) _ _ (fun i j _ _ => sh_dsum K A B n i j),
      e4_dsum m B n (sh A), e3_dsum K m B n (sh A), split_nm, dsum_lo K A B (n + 1) 0 0 (Nat.succ_pos n) (Nat.succ_pos n),
      show trace (toSemi K) (n + 1) A = K.add (A 0 0) (trace (toSemi K) n (sh A)) from LibDetKernel.sum_split0 K n _]
    have hz : sum (toSemi K) (fun t => K.mul (dsum K A B (n + 1) 0 (n + t + 1)) (Q3 K (dsum K A B (n + 1)) (n + m) (n + t))) (rng m) = K.zero := by
      refine Eq.trans (sum_ext (toSemi K) _ (fun _ => K.zero) (fun t => by rw [dsum_0hi]; exact DetChain.zero_mul' K _) _) ?_
      exact sum_zero (toSemi K) _
    rw [hz]
    have hlo : sum (toSemi K) (fun t => K.mul (dsum K A B (n + 1) 0 (t + 1)) (Q3 K (dsum K A B (n + 1)) (n + m) t)) (rng n)
        = K.add (K.add (sum (toSemi K) (fun t => K.mul (A 0 (t + 1)) (Q3 K A n t)) (rng n))
            (K.mul (trace (toSemi K) m B) (sum (toSemi K) (fun t => K.mul (A 0 (t + 1))
              (K.add (K.mul (A (t + 1) 0) (trace (toSemi K) n (sh A)))
                (K.neg (sum (toSemi K) (fun r => K.mul (A (t + 1) (r + 1)) (A (r + 1) 0)) (rng n))))) (rng n))))
            (K.mul (e2 K m B) (sum (toSemi K) (fun t => K.mul (A 0 (t + 1)) (A (t + 1) 0)) (rng n))) := by
      refine Eq.trans (sum_ext_mem (toSemi K) _ (fun t => K.add (K.add (K.mul (A 0 (t + 1)) (Q3 K A n t))
          (K.mul (trace (toSemi K) m B) (K.mul (A 0 (t + 1)) (K.add (K.mul (A (t + 1) 0) (trace (toSemi K) n (sh A)))
                (K.neg (sum (toSemi K) (fun r => K.mul (A (t + 1) (r + 1)) (A (r + 1) 0)) (rng n)))))))
          (K.mul (e2 K m B) (K.mul (A 0 (t + 1)) (A (t + 1) 0)))) _ (fun t ht => by
        have ht' := LibBinom.mem_rng ht
        rw [dsum_lo K A B (n + 1) 0 (t + 1) (Nat.succ_pos n) (Nat.succ_lt_succ ht'), Q3_dsum K A B n m t ht']
        generalize Q3 K A n t = Qv; generalize trace (toSemi K) m B = b; generalize e2 K m B = f
        generalize K.add (K.mul (A (t + 1) 0) (trace (toSemi K) n (sh A))) (K.neg (sum (toSemi K) (fun r => K.mul (A (t + 1) (r + 1)) (A (r + 1) 0)) (rng n))) = Yv
        generalize A 0 (t + 1) = bb; generalize A (t + 1) 0 = cc
        lib_ring)) ?_
      refine (LibSum.sum_add (toSemi K) _ _ _).trans ?_
      refine congr (congrArg K.add ((LibSum.sum_add (toSemi K) _ _ _).trans (congr (congrArg K.add rfl) (mul_sum (toSemi K) _ _ _).symm))) ?_
      exact (mul_sum (toSemi K) _ _ _).symm
    rw [hlo]
    generalize sum (toSemi K) (fun t => K.mul (A 0 (t + 1)) (Q3 K A n t)) (rng n) = SQ
    generalize sum (toSemi K) (fun t => K.mul (A 0 (t + 1))
              (K.add (K.mul (A (t + 1) 0) (trace (toSemi K) n (sh A)))
                (K.neg (sum (toSemi K) (fun r => K.mul (A (t + 1) (r + 1)) (A (r + 1) 0)) (rng n))))) (rng n) = Y
    generalize sum (toSemi K) (fun t => K.mul (A 0 (t + 1)) (A (t + 1) 0)) (rng n) = s
    generalize e4 K n (sh A) = E4; generalize e3 K n (sh A) = E3; generalize e2 K n (sh A) = E2; generalize trace (toSemi K) n (sh A) = T
    generalize trace (toSemi K) m B = b; generalize e2 K m B = f; generalize e3 K m B = g; generalize e4 K m B = hh
    generalize A 0 0 = a
    show K.add (K.add _ _) (K.neg (K.add (K.add (K.add SQ (K.mul b Y)) (K.mul f s)) K.zero)) = _
    lib_ring

end LibE4Dsum

#print axioms LibE4Dsum.q_lo
#print axioms LibE4Dsum.q_mid
#print axioms LibE4Dsum.q_hi
#print axioms LibE4Dsum.Q3_dsum
#print axioms LibE4Dsum.e4_dsum

#print axioms LibE4Dsum.hlo
#print axioms LibE4Dsum.hhi
#print axioms LibE4Dsum.hlohi
#print axioms LibE4Dsum.hhilo
#print axioms LibE4Dsum.add_lt_l
#print axioms LibE4Dsum.add_lt_r
#print axioms LibE4Dsum.Q3_ext
#print axioms LibE4Dsum.e4_ext
