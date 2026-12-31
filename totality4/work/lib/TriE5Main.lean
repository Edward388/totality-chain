/-
  lib/TriE5Main.lean — T46 shared library, cycle 658 (G467b): Q4 splitting for block upper triangular matrices.

    Q4_tri  t < n: Q4(M, t) = Q4(A, t) + trC·Q3(A, t) + e₂C·(…) + M_{t+1,0} e₃C
  Lean 4 core only, no axioms.
-/
import lib.TriE5

namespace LibTriE5Main
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibEulerSum LibE4Rec LibPermRows LibPermRows4 LibE5Rec LibE4Dsum LibE2Minors LibE3Minors LibD3Rows LibE5Dsum LibTriE2

variable {R : Type} (K : CRing R) (n : Nat) (M : Nat → Nat → R) (hz : ∀ i j, n + 1 ≤ i → j < n + 1 → M i j = K.zero)

include hz in
theorem Q4_tri (m t : Nat) (ht : t < n) :
    Q4 K M (n + m) t
      = K.add (K.add (K.add (Q4 K M n t) (K.mul (LibMat.trace (toSemi K) m (shf (n + 1) M)) (Q3 K M n t)))
          (K.mul (LibCharQuad.e2 K m (shf (n + 1) M)) (K.add (K.mul (M (t + 1) 0) (LibMat.trace (toSemi K) n (LibCharQuad.sh M)))
            (K.neg (sum (toSemi K) (fun r => K.mul (M (t + 1) (r + 1)) (M (r + 1) 0)) (rng n))))))
          (K.mul (M (t + 1) 0) (LibE3Rec.e3 K m (shf (n + 1) M))) := by
  have htrC : LibMat.trace (toSemi K) m (shf (n + 1) M) = sum (toSemi K) (fun s => M (n + s + 1) (n + s + 1)) (rng m) :=
    sum_ext (toSemi K) _ _ (fun s => by show M (n + 1 + s) (n + 1 + s) = _; rw [Nat.succ_add]) _
  unfold Q4
  rw [LibDsumPow.split_nm]
  -- the r < n part
  have zmem : ∀ (l : List Nat) (f : Nat → R), (∀ x, x ∈ l → f x = K.zero) → sum (toSemi K) f l = K.zero :=
    fun l f h => (sum_ext_mem (toSemi K) _ (fun _ => K.zero) l h).trans (sum_zero (toSemi K) _)
  have hlo : sum (toSemi K) (fun r => sum (toSemi K) (fun s => sum (toSemi K) (fun u => K.mul (I K r s) (K.mul (I K s u)
        (q4 K M t r s u))) (rng (n + m))) (rng (n + m))) (rng n)
      = K.add (K.add (sum (toSemi K) (fun r => sum (toSemi K) (fun s => sum (toSemi K) (fun u => K.mul (I K r s) (K.mul (I K s u) (q4 K M t r s u))) (rng n)) (rng n)) (rng n))
          (K.mul (LibMat.trace (toSemi K) m (shf (n + 1) M)) (Q3 K M n t)))
          (K.mul (LibCharQuad.e2 K m (shf (n + 1) M)) (K.add (K.mul (M (t + 1) 0) (LibMat.trace (toSemi K) n (LibCharQuad.sh M)))
            (K.neg (sum (toSemi K) (fun r => K.mul (M (t + 1) (r + 1)) (M (r + 1) 0)) (rng n))))) := by
    -- pointwise: three pieces at each r
    refine Eq.trans (sum_ext_mem (toSemi K) _ (fun r => K.add (K.add
        (sum (toSemi K) (fun s => sum (toSemi K) (fun u => K.mul (I K r s) (K.mul (I K s u) (q4 K M t r s u))) (rng n)) (rng n))
        (K.mul (LibMat.trace (toSemi K) m (shf (n + 1) M)) (sum (toSemi K) (fun s => K.mul (indK (toSemi K) (decide (r < s))) (q K M t r s)) (rng n))))
        (K.mul (LibCharQuad.e2 K m (shf (n + 1) M)) (K.add (K.mul (M (t + 1) 0) (M (r + 1) (r + 1))) (K.neg (K.mul (M (t + 1) (r + 1)) (M (r + 1) 0)))))) _ (fun r hr => by
      have hr' := LibBinom.mem_rng hr
      rw [LibDsumPow.split_nm]
      -- s < n
      have hs1 : sum (toSemi K) (fun s => sum (toSemi K) (fun u => K.mul (I K r s) (K.mul (I K s u) (q4 K M t r s u))) (rng (n + m))) (rng n)
          = K.add (sum (toSemi K) (fun s => sum (toSemi K) (fun u => K.mul (I K r s) (K.mul (I K s u) (q4 K M t r s u))) (rng n)) (rng n))
              (K.mul (LibMat.trace (toSemi K) m (shf (n + 1) M)) (sum (toSemi K) (fun s => K.mul (indK (toSemi K) (decide (r < s))) (q K M t r s)) (rng n))) := by
        refine Eq.trans (sum_ext_mem (toSemi K) _ (fun s => K.add (sum (toSemi K) (fun u => K.mul (I K r s) (K.mul (I K s u) (q4 K M t r s u))) (rng n))
            (K.mul (LibMat.trace (toSemi K) m (shf (n + 1) M)) (K.mul (indK (toSemi K) (decide (r < s))) (q K M t r s)))) _ (fun s hs => by
          have hs' := LibBinom.mem_rng hs
          rw [LibDsumPow.split_nm]
          refine congr (congrArg K.add (sum_ext_mem (toSemi K) _ _ _ (fun u hu => by rfl))) ?_
          refine Eq.trans (sum_ext (toSemi K) _ (fun u => K.mul (M (n + u + 1) (n + u + 1)) (K.mul (indK (toSemi K) (decide (r < s))) (q K M t r s))) (fun u => by
            rw [I_mixed K n s u hs', LibTriE5.tq4_mid1 K n M hz t r s u hr' hs']
            show K.mul (indK (toSemi K) (decide (r < s))) _ = _
            generalize indK (toSemi K) (decide (r < s)) = d; generalize q K M t r s = x; generalize M (n + u + 1) (n + u + 1) = y; show K.mul d (K.mul K.one (K.mul y x)) = _; lib_ring) _) ?_
          exact (LibSum.sum_mul (toSemi K) _ (fun u => M (n + u + 1) (n + u + 1)) _).symm.trans (congrArg (fun z => K.mul z _) htrC.symm))) ?_
        refine (LibSum.sum_add (toSemi K) _ _ _).trans (congr (congrArg K.add rfl) (mul_sum (toSemi K) _ _ _).symm)
      -- s = n + s'
      have hs2 : sum (toSemi K) (fun s => sum (toSemi K) (fun u => K.mul (I K r (n + s)) (K.mul (I K (n + s) u) (q4 K M t r (n + s) u))) (rng (n + m))) (rng m)
          = K.mul (LibCharQuad.e2 K m (shf (n + 1) M)) (K.add (K.mul (M (t + 1) 0) (M (r + 1) (r + 1))) (K.neg (K.mul (M (t + 1) (r + 1)) (M (r + 1) 0)))) := by
        rw [LibE2Minors.e2_minors K m (shf (n + 1) M)]; unfold S2m
        refine Eq.trans ?_ (LibSum.sum_mul (toSemi K) _ _ _).symm
        apply sum_ext (toSemi K); intro s
        rw [LibDsumPow.split_nm, zmem _ _ (fun u hu => by
          rw [I_back K n s u (LibBinom.mem_rng hu)]; generalize I K r (n + s) = d; generalize q4 K _ t r (n + s) u = q'; show K.mul d (K.mul K.zero q') = K.zero; lib_ring)]
        refine Eq.trans (K.zero_add _) ?_
        refine Eq.trans ?_ (LibSum.sum_mul (toSemi K) _ _ _).symm
        apply sum_ext (toSemi K); intro u
        rw [I_mixed K n r s hr', I_hh, LibTriE5.tq4_mid2 K n M hz t r s u hr']
        unfold I
        generalize indK (toSemi K) (decide (s < u)) = d; generalize m2 K (shf (n + 1) M) s u = x
        generalize K.add (K.mul (M (t + 1) 0) (M (r + 1) (r + 1))) (K.neg (K.mul (M (t + 1) (r + 1)) (M (r + 1) 0))) = y
        show K.mul K.one (K.mul d (K.mul x y)) = K.mul (K.mul d x) y; lib_ring
      rw [hs1, hs2])) ?_
    refine (LibSum.sum_add (toSemi K) _ _ _).trans ?_
    refine congr (congrArg K.add ((LibSum.sum_add (toSemi K) _ _ _).trans (congr (congrArg K.add rfl) (mul_sum (toSemi K) _ _ _).symm))) ?_
    refine Eq.trans (mul_sum (toSemi K) _ _ _).symm (congrArg (K.mul _) ?_)
    refine (LibSum.sum_add (toSemi K) _ _ _).trans ?_
    rw [LibSum.sum_neg K]
    exact congr (congrArg K.add (mul_sum (toSemi K) _ _ _).symm) rfl
  have hhi : sum (toSemi K) (fun r => sum (toSemi K) (fun s => sum (toSemi K) (fun u => K.mul (I K (n + r) s) (K.mul (I K s u)
        (q4 K M t (n + r) s u))) (rng (n + m))) (rng (n + m))) (rng m)
      = K.mul (M (t + 1) 0) (LibE3Rec.e3 K m (shf (n + 1) M)) := by
    rw [LibE3Minors.e3_minors K m (shf (n + 1) M)]; unfold S3m
    refine Eq.trans ?_ (mul_sum (toSemi K) _ _ _).symm
    apply sum_ext (toSemi K); intro r
    rw [LibDsumPow.split_nm, zmem _ _ (fun s hs => by
      apply zmem; intro u _
      rw [I_back K n r s (LibBinom.mem_rng hs)]; exact DetChain.zero_mul' K _)]
    refine Eq.trans (K.zero_add _) ?_
    refine Eq.trans ?_ (mul_sum (toSemi K) _ _ _).symm
    apply sum_ext (toSemi K); intro s
    rw [LibDsumPow.split_nm, zmem _ _ (fun u hu => by
      rw [I_back K n s u (LibBinom.mem_rng hu)]; generalize I K (n + r) (n + s) = d; generalize q4 K _ t (n + r) (n + s) u = q'; show K.mul d (K.mul K.zero q') = K.zero; lib_ring)]
    refine Eq.trans (K.zero_add _) ?_
    refine Eq.trans ?_ (mul_sum (toSemi K) _ _ _).symm
    apply sum_ext (toSemi K); intro u
    rw [I_hh, I_hh, LibTriE5.tq4_hi3 K n M hz t r s u]
    generalize I K r s = d1; generalize I K s u = d2; generalize m3 K (shf (n + 1) M) r s u = x; generalize M (t + 1) 0 = a
    show _ = K.mul a (K.mul d1 (K.mul d2 x)); lib_ring
  rw [hlo, hhi]

include hz in
theorem Q4_low (m t : Nat) : Q4 K M (n + m) (n + t) = K.zero := by
  unfold Q4
  refine Eq.trans (sum_ext (toSemi K) _ (fun _ => K.zero) (fun r => ?_) _) (sum_zero (toSemi K) _)
  refine Eq.trans (sum_ext (toSemi K) _ (fun _ => K.zero) (fun s => ?_) _) (sum_zero (toSemi K) _)
  refine Eq.trans (sum_ext (toSemi K) _ (fun _ => K.zero) (fun u => ?_) _) (sum_zero (toSemi K) _)
  cases Nat.lt_or_ge r s with
  | inr h => rw [LibE5Rec.I_ge K r s h]; exact DetChain.zero_mul' K _
  | inl hrs =>
    cases Nat.lt_or_ge s u with
    | inr h => rw [LibE5Rec.I_ge K s u h]; show K.mul _ (K.mul K.zero _) = K.zero; generalize I K r s = a; generalize q4 K M (n + t) r s u = q'; lib_ring
    | inl hsu => rw [LibTriE5.tq4_low K n M hz t r s u hrs hsu]; generalize I K r s = a; generalize I K s u = b; show K.mul a (K.mul b K.zero) = K.zero; lib_ring

/-- **e5(block upper triangular) = Σ_{a+b=5} e_a(A) e_b(C).** -/
theorem tri_e5 (m : Nat) : ∀ (n : Nat) (M : Nat → Nat → R), (∀ i j, n ≤ i → j < n → M i j = K.zero) →
    e5 K (n + m) M
      = K.add (K.add (K.add (K.add (K.add (e5 K n M) (K.mul (e4 K n M) (trace (toSemi K) m (shf n M)))) (K.mul (LibE3Rec.e3 K n M) (LibCharQuad.e2 K m (shf n M))))
          (K.mul (LibCharQuad.e2 K n M) (LibE3Rec.e3 K m (shf n M)))) (K.mul (trace (toSemi K) n M) (e4 K m (shf n M)))) (e5 K m (shf n M))
  | 0, M, _ => by
    rw [Nat.zero_add]
    refine Eq.trans (LibE5DsumMain.e5_ext K m _ (shf 0 M) (fun i j _ _ => by show M i j = M (0 + i) (0 + j); rw [Nat.zero_add, Nat.zero_add])) ?_
    show _ = K.add (K.add (K.add (K.add (K.add K.zero (K.mul K.zero _)) (K.mul K.zero _)) (K.mul K.zero _)) (K.mul K.zero _)) _
    lib_ring
  | n + 1, M, hz => by
    rw [Nat.succ_add]
    show K.add (K.add (e5 K (n + m) (LibCharQuad.sh M)) (K.mul (M 0 0) (e4 K (n + m) (LibCharQuad.sh M))))
        (K.neg (sum (toSemi K) (fun t => K.mul (M 0 (t + 1)) (Q4 K M (n + m) t)) (rng (n + m))))
      = K.add (K.add (K.add (K.add (K.add (K.add (K.add (e5 K n (LibCharQuad.sh M)) (K.mul (M 0 0) (e4 K n (LibCharQuad.sh M))))
            (K.neg (sum (toSemi K) (fun t => K.mul (M 0 (t + 1)) (Q4 K M n t)) (rng n))))
          (K.mul (K.add (K.add (e4 K n (LibCharQuad.sh M)) (K.mul (M 0 0) (LibE3Rec.e3 K n (LibCharQuad.sh M))))
            (K.neg (sum (toSemi K) (fun t => K.mul (M 0 (t + 1)) (Q3 K M n t)) (rng n)))) (trace (toSemi K) m (shf (n + 1) M))))
          (K.mul (K.add (K.add (LibE3Rec.e3 K n (LibCharQuad.sh M)) (K.mul (M 0 0) (LibCharQuad.e2 K n (LibCharQuad.sh M))))
            (K.neg (sum (toSemi K) (fun t => K.mul (M 0 (t + 1))
              (K.add (K.mul (M (t + 1) 0) (trace (toSemi K) n (LibCharQuad.sh M)))
                (K.neg (sum (toSemi K) (fun r => K.mul (M (t + 1) (r + 1)) (M (r + 1) 0)) (rng n))))) (rng n)))) (LibCharQuad.e2 K m (shf (n + 1) M))))
          (K.mul (K.add (K.add (LibCharQuad.e2 K n (LibCharQuad.sh M)) (K.mul (M 0 0) (trace (toSemi K) n (LibCharQuad.sh M))))
            (K.neg (sum (toSemi K) (fun t => K.mul (M 0 (t + 1)) (M (t + 1) 0)) (rng n)))) (LibE3Rec.e3 K m (shf (n + 1) M))))
          (K.mul (trace (toSemi K) (n + 1) M) (e4 K m (shf (n + 1) M)))) (e5 K m (shf (n + 1) M))
    have hz' : ∀ i j, n ≤ i → j < n → LibCharQuad.sh M i j = K.zero := fun i j hi hj => hz _ _ (Nat.succ_le_succ hi) (Nat.succ_lt_succ hj)
    have hs : ∀ i j, i < m → j < m → shf n (LibCharQuad.sh M) i j = shf (n + 1) M i j := fun i j _ _ => by
      show M (n + i + 1) (n + j + 1) = M (n + 1 + i) (n + 1 + j); rw [Nat.succ_add, Nat.succ_add]
    rw [tri_e5 m n (LibCharQuad.sh M) hz', LibTriE4.tri_e4 K m n (LibCharQuad.sh M) hz', LibE5DsumMain.e5_ext K m _ _ hs, e4_ext K m _ _ hs,
      LibE3Dsum.e3_ext K m _ _ hs, LibE2Dsum.e2_ext K m _ _ hs, LibE2Dsum.tr_ext K m _ _ hs,
      LibDsumPow.split_nm, show trace (toSemi K) (n + 1) M = K.add (M 0 0) (trace (toSemi K) n (LibCharQuad.sh M)) from LibDetKernel.sum_split0 K n _]
    have hz0 : sum (toSemi K) (fun t => K.mul (M 0 (n + t + 1)) (Q4 K M (n + m) (n + t))) (rng m) = K.zero := by
      refine Eq.trans (sum_ext (toSemi K) _ (fun _ => K.zero) (fun t => by
        rw [Q4_low K n M hz m t]; show K.mul _ K.zero = K.zero; generalize M 0 (n + t + 1) = u; lib_ring) _) ?_
      exact sum_zero (toSemi K) _
    rw [hz0]
    have hlo : sum (toSemi K) (fun t => K.mul (M 0 (t + 1)) (Q4 K M (n + m) t)) (rng n)
        = K.add (K.add (K.add (sum (toSemi K) (fun t => K.mul (M 0 (t + 1)) (Q4 K M n t)) (rng n))
            (K.mul (trace (toSemi K) m (shf (n + 1) M)) (sum (toSemi K) (fun t => K.mul (M 0 (t + 1)) (Q3 K M n t)) (rng n))))
            (K.mul (LibCharQuad.e2 K m (shf (n + 1) M)) (sum (toSemi K) (fun t => K.mul (M 0 (t + 1))
              (K.add (K.mul (M (t + 1) 0) (trace (toSemi K) n (LibCharQuad.sh M)))
                (K.neg (sum (toSemi K) (fun r => K.mul (M (t + 1) (r + 1)) (M (r + 1) 0)) (rng n))))) (rng n))))
            (K.mul (LibE3Rec.e3 K m (shf (n + 1) M)) (sum (toSemi K) (fun t => K.mul (M 0 (t + 1)) (M (t + 1) 0)) (rng n))) := by
      refine Eq.trans (sum_ext_mem (toSemi K) _ (fun t => K.add (K.add (K.add (K.mul (M 0 (t + 1)) (Q4 K M n t))
          (K.mul (trace (toSemi K) m (shf (n + 1) M)) (K.mul (M 0 (t + 1)) (Q3 K M n t))))
          (K.mul (LibCharQuad.e2 K m (shf (n + 1) M)) (K.mul (M 0 (t + 1)) (K.add (K.mul (M (t + 1) 0) (trace (toSemi K) n (LibCharQuad.sh M)))
                (K.neg (sum (toSemi K) (fun r => K.mul (M (t + 1) (r + 1)) (M (r + 1) 0)) (rng n)))))))
          (K.mul (LibE3Rec.e3 K m (shf (n + 1) M)) (K.mul (M 0 (t + 1)) (M (t + 1) 0)))) _ (fun t ht => by
        have ht' := LibBinom.mem_rng ht
        rw [Q4_tri K n M hz m t ht']
        generalize Q4 K M n t = Qv; generalize Q3 K M n t = Pv; generalize trace (toSemi K) m (shf (n + 1) M) = b
        generalize LibCharQuad.e2 K m (shf (n + 1) M) = f; generalize LibE3Rec.e3 K m (shf (n + 1) M) = g
        generalize K.add (K.mul (M (t + 1) 0) (trace (toSemi K) n (LibCharQuad.sh M))) (K.neg (sum (toSemi K) (fun r => K.mul (M (t + 1) (r + 1)) (M (r + 1) 0)) (rng n))) = Yv
        generalize M 0 (t + 1) = bb; generalize M (t + 1) 0 = cc
        lib_ring)) ?_
      refine (LibSum.sum_add (toSemi K) _ _ _).trans ?_
      refine congr (congrArg K.add ((LibSum.sum_add (toSemi K) _ _ _).trans (congr (congrArg K.add
        ((LibSum.sum_add (toSemi K) _ _ _).trans (congr (congrArg K.add rfl) (mul_sum (toSemi K) _ _ _).symm))) (mul_sum (toSemi K) _ _ _).symm))) ?_
      exact (mul_sum (toSemi K) _ _ _).symm
    rw [hlo]
    generalize sum (toSemi K) (fun t => K.mul (M 0 (t + 1)) (Q4 K M n t)) (rng n) = S4'
    generalize sum (toSemi K) (fun t => K.mul (M 0 (t + 1)) (Q3 K M n t)) (rng n) = S3
    generalize sum (toSemi K) (fun t => K.mul (M 0 (t + 1))
              (K.add (K.mul (M (t + 1) 0) (trace (toSemi K) n (LibCharQuad.sh M)))
                (K.neg (sum (toSemi K) (fun r => K.mul (M (t + 1) (r + 1)) (M (r + 1) 0)) (rng n))))) (rng n) = Y
    generalize sum (toSemi K) (fun t => K.mul (M 0 (t + 1)) (M (t + 1) 0)) (rng n) = s
    generalize e5 K n (LibCharQuad.sh M) = E5; generalize e4 K n (LibCharQuad.sh M) = E4; generalize LibE3Rec.e3 K n (LibCharQuad.sh M) = E3
    generalize LibCharQuad.e2 K n (LibCharQuad.sh M) = E2; generalize trace (toSemi K) n (LibCharQuad.sh M) = T
    generalize trace (toSemi K) m (shf (n + 1) M) = b; generalize LibCharQuad.e2 K m (shf (n + 1) M) = f; generalize LibE3Rec.e3 K m (shf (n + 1) M) = g
    generalize e4 K m (shf (n + 1) M) = hh; generalize e5 K m (shf (n + 1) M) = kk
    generalize M 0 0 = a
    show K.add (K.add _ _) (K.neg (K.add (K.add (K.add (K.add S4' (K.mul b S3)) (K.mul f Y)) (K.mul g s)) K.zero)) = _
    lib_ring

end LibTriE5Main

#print axioms LibTriE5Main.Q4_tri
#print axioms LibTriE5Main.tri_e5

#print axioms LibTriE5Main.Q4_low
