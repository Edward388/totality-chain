/-
  lib/TriE4.lean — T46 shared library, cycle 633 (G411 = G408): x⁴ coefficient of block upper-triangular matrices.

  Any commutative ring, M (n+m)², lower-left block 0, C = shf n M:
    tq_lo, tq_mid, tq_hi, tq_low   block cases of q (0 if t is a row of the lower block)
    tri_e4   e4(M) = e4A + e3A·trC + e2A·e2C + trA·e3C + e4C
  Lean 4 core only, no axioms.
-/
import lib.E4Five

namespace LibTriE4
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibCharQuad LibDsumPow LibE2Dsum LibE3Rec LibE3Dsum LibE4Rec LibPermRows LibE2Minors LibTriE2 LibTriE3 LibE4Dsum

variable {R : Type} (K : CRing R) (n : Nat) (M : Nat → Nat → R) (hz : ∀ i j, n + 1 ≤ i → j < n + 1 → M i j = K.zero)

include hz in
theorem tq_mid (t r s : Nat) (hr : r < n) :
    q K M t r (n + s)
      = K.mul (M (n + s + 1) (n + s + 1)) (K.add (K.mul (M (t + 1) 0) (M (r + 1) (r + 1))) (K.neg (K.mul (M (t + 1) (r + 1)) (M (r + 1) 0)))) := by
  unfold q d3; dsimp only
  rw [hz (n + s + 1) 0 (Nat.succ_le_succ (Nat.le_add_right n s)) (Nat.succ_pos n),
    hz (n + s + 1) (r + 1) (Nat.succ_le_succ (Nat.le_add_right n s)) (Nat.succ_lt_succ hr)]
  generalize M (t + 1) 0 = a0; generalize M (t + 1) (r + 1) = a1; generalize M (t + 1) (n + s + 1) = a2
  generalize M (r + 1) 0 = b0; generalize M (r + 1) (r + 1) = b1; generalize M (r + 1) (n + s + 1) = b2
  generalize M (n + s + 1) (n + s + 1) = c2; lib_ring

include hz in
theorem tq_hi (t r s : Nat) :
    q K M t (n + r) (n + s) = K.mul (M (t + 1) 0) (m2 K (shf (n + 1) M) r s) := by
  unfold q d3 m2 shf; dsimp only
  rw [hz (n + r + 1) 0 (Nat.succ_le_succ (Nat.le_add_right n r)) (Nat.succ_pos n),
    hz (n + s + 1) 0 (Nat.succ_le_succ (Nat.le_add_right n s)) (Nat.succ_pos n),
    show n + 1 + r = n + r + 1 from Nat.succ_add n r, show n + 1 + s = n + s + 1 from Nat.succ_add n s]
  generalize M (t + 1) 0 = a; generalize M (t + 1) (n + r + 1) = a1; generalize M (t + 1) (n + s + 1) = a2
  generalize M (n + r + 1) (n + r + 1) = x; generalize M (n + r + 1) (n + s + 1) = y
  generalize M (n + s + 1) (n + r + 1) = z; generalize M (n + s + 1) (n + s + 1) = w; lib_ring

include hz in
/-- q = 0 if t is a row of the lower block. -/
theorem tq_low (t r s : Nat) (hrs : r < s) : q K M (n + t) r s = K.zero := by
  unfold q d3; dsimp only
  have hu0 : M (n + t + 1) 0 = K.zero := hz _ 0 (Nat.succ_le_succ (Nat.le_add_right n t)) (Nat.succ_pos n)
  rw [hu0]
  cases Nat.lt_or_ge r n with
  | inl hr =>
    rw [hz (n + t + 1) (r + 1) (Nat.succ_le_succ (Nat.le_add_right n t)) (Nat.succ_lt_succ hr)]
    cases Nat.lt_or_ge s n with
    | inl hs =>
      rw [hz (n + t + 1) (s + 1) (Nat.succ_le_succ (Nat.le_add_right n t)) (Nat.succ_lt_succ hs)]
      generalize M (r + 1) 0 = b0; generalize M (r + 1) (r + 1) = b1; generalize M (r + 1) (s + 1) = b2
      generalize M (s + 1) 0 = c0; generalize M (s + 1) (r + 1) = c1; generalize M (s + 1) (s + 1) = c2; lib_ring
    | inr hs =>
      rw [hz (s + 1) 0 (Nat.le_succ_of_le hs |> fun h => Nat.succ_le_succ hs) (Nat.succ_pos n),
        hz (s + 1) (r + 1) (Nat.succ_le_succ hs) (Nat.succ_lt_succ hr)]
      generalize M (r + 1) 0 = b0; generalize M (r + 1) (r + 1) = b1; generalize M (r + 1) (s + 1) = b2
      generalize M (n + t + 1) (s + 1) = u2; generalize M (s + 1) (s + 1) = c2; lib_ring
  | inr hr =>
    have hs : n ≤ s := Nat.le_trans hr (Nat.le_of_lt hrs)
    rw [hz (r + 1) 0 (Nat.succ_le_succ hr) (Nat.succ_pos n), hz (s + 1) 0 (Nat.succ_le_succ hs) (Nat.succ_pos n)]
    generalize M (n + t + 1) (r + 1) = u1; generalize M (n + t + 1) (s + 1) = u2
    generalize M (r + 1) (r + 1) = b1; generalize M (r + 1) (s + 1) = b2
    generalize M (s + 1) (r + 1) = c1; generalize M (s + 1) (s + 1) = c2; lib_ring

include hz in
theorem Q3_tri (m t : Nat) (ht : t < n) :
    Q3 K M (n + m) t
      = K.add (K.add (Q3 K M n t)
          (K.mul (trace (toSemi K) m (shf (n + 1) M)) (K.add (K.mul (M (t + 1) 0) (trace (toSemi K) n (sh M)))
            (K.neg (sum (toSemi K) (fun r => K.mul (M (t + 1) (r + 1)) (M (r + 1) 0)) (rng n))))))
          (K.mul (M (t + 1) 0) (e2 K m (shf (n + 1) M))) := by
  unfold Q3
  rw [split_nm]
  have htrC : trace (toSemi K) m (shf (n + 1) M) = sum (toSemi K) (fun s => M (n + s + 1) (n + s + 1)) (rng m) :=
    sum_ext (toSemi K) _ _ (fun s => by show M (n + 1 + s) (n + 1 + s) = _; rw [Nat.succ_add]) _
  have hlo_part : sum (toSemi K) (fun r => sum (toSemi K) (fun s => K.mul (indK (toSemi K) (decide (r < s))) (q K M t r s)) (rng (n + m))) (rng n)
      = K.add (sum (toSemi K) (fun r => sum (toSemi K) (fun s => K.mul (indK (toSemi K) (decide (r < s))) (q K M t r s)) (rng n)) (rng n))
          (K.mul (trace (toSemi K) m (shf (n + 1) M)) (K.add (K.mul (M (t + 1) 0) (trace (toSemi K) n (sh M)))
            (K.neg (sum (toSemi K) (fun r => K.mul (M (t + 1) (r + 1)) (M (r + 1) 0)) (rng n))))) := by
    rw [htrC]
    refine Eq.trans (sum_ext_mem (toSemi K) _ (fun r => K.add (sum (toSemi K) (fun s => K.mul (indK (toSemi K) (decide (r < s))) (q K M t r s)) (rng n))
        (K.mul (sum (toSemi K) (fun s => M (n + s + 1) (n + s + 1)) (rng m)) (K.add (K.mul (M (t + 1) 0) (M (r + 1) (r + 1))) (K.neg (K.mul (M (t + 1) (r + 1)) (M (r + 1) 0)))))) _ (fun r hr => by
      have hr' := LibBinom.mem_rng hr
      rw [split_nm]
      refine congr (congrArg K.add rfl) ?_
      refine Eq.trans (sum_ext (toSemi K) _ (fun s => K.mul (M (n + s + 1) (n + s + 1)) (K.add (K.mul (M (t + 1) 0) (M (r + 1) (r + 1))) (K.neg (K.mul (M (t + 1) (r + 1)) (M (r + 1) 0))))) (fun s => by
        rw [tq_mid K n M hz t r s hr', decide_eq_true (Nat.lt_of_lt_of_le hr' (Nat.le_add_right n s))]
        show K.mul K.one _ = _; generalize K.mul (M (n + s + 1) (n + s + 1)) _ = z; lib_ring) _) ?_
      exact (LibSum.sum_mul (toSemi K) _ (fun s => M (n + s + 1) (n + s + 1)) _).symm)) ?_
    refine (LibSum.sum_add (toSemi K) _ _ _).trans (congr (congrArg K.add rfl) ?_)
    refine Eq.trans (mul_sum (toSemi K) _ _ _).symm (congrArg (K.mul _) ?_)
    refine (LibSum.sum_add (toSemi K) _ _ _).trans ?_
    rw [LibSum.sum_neg K]
    exact congr (congrArg K.add (mul_sum (toSemi K) _ _ _).symm) rfl
  have hhi_part : sum (toSemi K) (fun r => sum (toSemi K) (fun s => K.mul (indK (toSemi K) (decide (n + r < s))) (q K M t (n + r) s)) (rng (n + m))) (rng m)
      = K.mul (M (t + 1) 0) (e2 K m (shf (n + 1) M)) := by
    rw [e2_minors K m _]; unfold S2m
    refine Eq.trans ?_ (mul_sum (toSemi K) _ _ _).symm
    apply sum_ext (toSemi K); intro r
    rw [split_nm]
    have hz0 : sum (toSemi K) (fun s => K.mul (indK (toSemi K) (decide (n + r < s))) (q K M t (n + r) s)) (rng n) = K.zero := by
      refine Eq.trans (sum_ext_mem (toSemi K) _ (fun _ => K.zero) _ (fun s hs => by
        rw [decide_eq_false (fun h => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_add_right n r) h) (Nat.le_of_lt (LibBinom.mem_rng hs))))]
        exact DetChain.zero_mul' K _)) ?_
      exact sum_zero (toSemi K) _
    rw [hz0]
    refine Eq.trans (K.zero_add _) ?_
    refine Eq.trans ?_ (mul_sum (toSemi K) _ _ _).symm
    apply sum_ext (toSemi K); intro s
    rw [tq_hi K n M hz t r s, LibGS.decide_congr (p := n + r < n + s) (q := r < s) (add_lt_l n r s) (add_lt_r n r s)]
    show _ = K.mul (M (t + 1) 0) (K.mul _ _)
    generalize indK (toSemi K) (decide (r < s)) = d; generalize m2 K (shf (n + 1) M) r s = x; generalize M (t + 1) 0 = a; lib_ring
  rw [hlo_part, hhi_part]

include hz in
theorem Q3_low (m t : Nat) : Q3 K M (n + m) (n + t) = K.zero := by
  unfold Q3
  refine Eq.trans (sum_ext (toSemi K) _ (fun _ => K.zero) (fun r => by
    refine Eq.trans (sum_ext (toSemi K) _ (fun _ => K.zero) (fun s => by
      cases Nat.lt_or_ge r s with
      | inl h => rw [tq_low K n M hz t r s h]; show K.mul _ K.zero = K.zero; generalize indK (toSemi K) (decide (r < s)) = d; lib_ring
      | inr h => rw [decide_eq_false (Nat.not_lt_of_le h)]; exact DetChain.zero_mul' K _) _) ?_
    exact sum_zero (toSemi K) _) _) ?_
  exact sum_zero (toSemi K) _

/-- **e4(block upper-triangular) = e4A + e3A·trC + e2A·e2C + trA·e3C + e4C.** -/
theorem tri_e4 (m : Nat) : ∀ (n : Nat) (M : Nat → Nat → R), (∀ i j, n ≤ i → j < n → M i j = K.zero) →
    e4 K (n + m) M
      = K.add (K.add (K.add (K.add (e4 K n M) (K.mul (e3 K n M) (trace (toSemi K) m (shf n M)))) (K.mul (e2 K n M) (e2 K m (shf n M))))
          (K.mul (trace (toSemi K) n M) (e3 K m (shf n M)))) (e4 K m (shf n M))
  | 0, M, _ => by
    rw [Nat.zero_add]
    refine Eq.trans (e4_ext K m _ (shf 0 M) (fun i j _ _ => by show M i j = M (0 + i) (0 + j); rw [Nat.zero_add, Nat.zero_add])) ?_
    show _ = K.add (K.add (K.add (K.add K.zero (K.mul K.zero _)) (K.mul K.zero _)) (K.mul K.zero _)) _
    lib_ring
  | n + 1, M, hz => by
    rw [Nat.succ_add]
    show K.add (K.add (e4 K (n + m) (sh M)) (K.mul (M 0 0) (e3 K (n + m) (sh M))))
        (K.neg (sum (toSemi K) (fun t => K.mul (M 0 (t + 1)) (Q3 K M (n + m) t)) (rng (n + m))))
      = K.add (K.add (K.add (K.add (K.add (K.add (e4 K n (sh M)) (K.mul (M 0 0) (e3 K n (sh M))))
            (K.neg (sum (toSemi K) (fun t => K.mul (M 0 (t + 1)) (Q3 K M n t)) (rng n))))
          (K.mul (K.add (K.add (e3 K n (sh M)) (K.mul (M 0 0) (e2 K n (sh M))))
            (K.neg (sum (toSemi K) (fun t => K.mul (M 0 (t + 1))
              (K.add (K.mul (M (t + 1) 0) (trace (toSemi K) n (sh M)))
                (K.neg (sum (toSemi K) (fun r => K.mul (M (t + 1) (r + 1)) (M (r + 1) 0)) (rng n))))) (rng n)))) (trace (toSemi K) m (shf (n + 1) M))))
          (K.mul (K.add (K.add (e2 K n (sh M)) (K.mul (M 0 0) (trace (toSemi K) n (sh M))))
            (K.neg (sum (toSemi K) (fun t => K.mul (M 0 (t + 1)) (M (t + 1) 0)) (rng n)))) (e2 K m (shf (n + 1) M))))
          (K.mul (trace (toSemi K) (n + 1) M) (e3 K m (shf (n + 1) M)))) (e4 K m (shf (n + 1) M))
    have hz' : ∀ i j, n ≤ i → j < n → sh M i j = K.zero := fun i j hi hj => hz _ _ (Nat.succ_le_succ hi) (Nat.succ_lt_succ hj)
    have hs : ∀ i j, i < m → j < m → shf n (sh M) i j = shf (n + 1) M i j := fun i j _ _ => by
      show M (n + i + 1) (n + j + 1) = M (n + 1 + i) (n + 1 + j); rw [Nat.succ_add, Nat.succ_add]
    rw [tri_e4 m n (sh M) hz', tri_e3 K m n (sh M) hz', e4_ext K m _ _ hs, e3_ext K m _ _ hs, e2_ext K m _ _ hs, tr_ext K m _ _ hs,
      split_nm, show trace (toSemi K) (n + 1) M = K.add (M 0 0) (trace (toSemi K) n (sh M)) from LibDetKernel.sum_split0 K n _]
    have hz0 : sum (toSemi K) (fun t => K.mul (M 0 (n + t + 1)) (Q3 K M (n + m) (n + t))) (rng m) = K.zero := by
      refine Eq.trans (sum_ext (toSemi K) _ (fun _ => K.zero) (fun t => by
        rw [Q3_low K n M hz m t]; show K.mul _ K.zero = K.zero; generalize M 0 (n + t + 1) = u; lib_ring) _) ?_
      exact sum_zero (toSemi K) _
    rw [hz0]
    have hlo : sum (toSemi K) (fun t => K.mul (M 0 (t + 1)) (Q3 K M (n + m) t)) (rng n)
        = K.add (K.add (sum (toSemi K) (fun t => K.mul (M 0 (t + 1)) (Q3 K M n t)) (rng n))
            (K.mul (trace (toSemi K) m (shf (n + 1) M)) (sum (toSemi K) (fun t => K.mul (M 0 (t + 1))
              (K.add (K.mul (M (t + 1) 0) (trace (toSemi K) n (sh M)))
                (K.neg (sum (toSemi K) (fun r => K.mul (M (t + 1) (r + 1)) (M (r + 1) 0)) (rng n))))) (rng n))))
            (K.mul (e2 K m (shf (n + 1) M)) (sum (toSemi K) (fun t => K.mul (M 0 (t + 1)) (M (t + 1) 0)) (rng n))) := by
      refine Eq.trans (sum_ext_mem (toSemi K) _ (fun t => K.add (K.add (K.mul (M 0 (t + 1)) (Q3 K M n t))
          (K.mul (trace (toSemi K) m (shf (n + 1) M)) (K.mul (M 0 (t + 1)) (K.add (K.mul (M (t + 1) 0) (trace (toSemi K) n (sh M)))
                (K.neg (sum (toSemi K) (fun r => K.mul (M (t + 1) (r + 1)) (M (r + 1) 0)) (rng n)))))))
          (K.mul (e2 K m (shf (n + 1) M)) (K.mul (M 0 (t + 1)) (M (t + 1) 0)))) _ (fun t ht => by
        have ht' := LibBinom.mem_rng ht
        rw [Q3_tri K n M hz m t ht']
        generalize Q3 K M n t = Qv; generalize trace (toSemi K) m (shf (n + 1) M) = b; generalize e2 K m (shf (n + 1) M) = f
        generalize K.add (K.mul (M (t + 1) 0) (trace (toSemi K) n (sh M))) (K.neg (sum (toSemi K) (fun r => K.mul (M (t + 1) (r + 1)) (M (r + 1) 0)) (rng n))) = Yv
        generalize M 0 (t + 1) = bb; generalize M (t + 1) 0 = cc
        lib_ring)) ?_
      refine (LibSum.sum_add (toSemi K) _ _ _).trans ?_
      refine congr (congrArg K.add ((LibSum.sum_add (toSemi K) _ _ _).trans (congr (congrArg K.add rfl) (mul_sum (toSemi K) _ _ _).symm))) ?_
      exact (mul_sum (toSemi K) _ _ _).symm
    rw [hlo]
    generalize sum (toSemi K) (fun t => K.mul (M 0 (t + 1)) (Q3 K M n t)) (rng n) = SQ
    generalize sum (toSemi K) (fun t => K.mul (M 0 (t + 1))
              (K.add (K.mul (M (t + 1) 0) (trace (toSemi K) n (sh M)))
                (K.neg (sum (toSemi K) (fun r => K.mul (M (t + 1) (r + 1)) (M (r + 1) 0)) (rng n))))) (rng n) = Y
    generalize sum (toSemi K) (fun t => K.mul (M 0 (t + 1)) (M (t + 1) 0)) (rng n) = s
    generalize e4 K n (sh M) = E4; generalize e3 K n (sh M) = E3; generalize e2 K n (sh M) = E2; generalize trace (toSemi K) n (sh M) = T
    generalize trace (toSemi K) m (shf (n + 1) M) = b; generalize e2 K m (shf (n + 1) M) = f; generalize e3 K m (shf (n + 1) M) = g
    generalize e4 K m (shf (n + 1) M) = hh; generalize M 0 0 = a
    show K.add (K.add _ _) (K.neg (K.add (K.add (K.add SQ (K.mul b Y)) (K.mul f s)) K.zero)) = _
    lib_ring

end LibTriE4

#print axioms LibTriE4.tq_mid
#print axioms LibTriE4.tq_hi
#print axioms LibTriE4.tq_low
#print axioms LibTriE4.Q3_tri
#print axioms LibTriE4.Q3_low
#print axioms LibTriE4.tri_e4
