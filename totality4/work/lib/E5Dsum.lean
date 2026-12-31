/-
  lib/E5Dsum.lean — T46 shared library, cycle 652 (G450b): block cases of q4 (4×4 minors) in a direct sum.

  Any commutative ring, D = A ⊕ B ((n+1) blocks), t < n:
    q4_lo     t, r, s, u < n:        q4_D = q4_A
    q4_mid1   r, s < n, u = n + u':   q4_D = B_{u'u'} · q_A(t, r, s)
    q4_mid2   r < n, s, u ≥ n:        q4_D = m2(B; s', u') · (A_{t+1,0}A_{r+1,r+1} − A_{t+1,r+1}A_{r+1,0})
    q4_hi3    r, s, u ≥ n:            q4_D = A_{t+1,0} · m3(B; r', s', u')
  Lean 4 core only, no axioms.
-/
import lib.E3Minors

namespace LibE5Dsum
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibEulerSum LibE4Rec LibPermRows LibPermRows4 LibE5Rec LibE4Dsum LibE2Minors LibE3Minors LibD3Rows

variable {R : Type} (K : CRing R) (A B : Nat → Nat → R) (n : Nat)

theorem q4_lo (t r s u : Nat) (ht : t < n) (hr : r < n) (hs : s < n) (hu : u < n) :
    q4 K (dsum K A B (n + 1)) t r s u = q4 K A t r s u := by
  unfold q4 d4 d3; dsimp only
  (try rw [hlo K A B n (t + 1) 0 (Nat.succ_lt_succ ht) (Nat.succ_pos n)])
  (try rw [hlo K A B n (t + 1) (r + 1) (Nat.succ_lt_succ ht) (Nat.succ_lt_succ hr)])
  (try rw [hlo K A B n (t + 1) (s + 1) (Nat.succ_lt_succ ht) (Nat.succ_lt_succ hs)])
  (try rw [hlo K A B n (t + 1) (u + 1) (Nat.succ_lt_succ ht) (Nat.succ_lt_succ hu)])
  (try rw [hlo K A B n (r + 1) 0 (Nat.succ_lt_succ hr) (Nat.succ_pos n)])
  (try rw [hlo K A B n (r + 1) (r + 1) (Nat.succ_lt_succ hr) (Nat.succ_lt_succ hr)])
  (try rw [hlo K A B n (r + 1) (s + 1) (Nat.succ_lt_succ hr) (Nat.succ_lt_succ hs)])
  (try rw [hlo K A B n (r + 1) (u + 1) (Nat.succ_lt_succ hr) (Nat.succ_lt_succ hu)])
  (try rw [hlo K A B n (s + 1) 0 (Nat.succ_lt_succ hs) (Nat.succ_pos n)])
  (try rw [hlo K A B n (s + 1) (r + 1) (Nat.succ_lt_succ hs) (Nat.succ_lt_succ hr)])
  (try rw [hlo K A B n (s + 1) (s + 1) (Nat.succ_lt_succ hs) (Nat.succ_lt_succ hs)])
  (try rw [hlo K A B n (s + 1) (u + 1) (Nat.succ_lt_succ hs) (Nat.succ_lt_succ hu)])
  (try rw [hlo K A B n (u + 1) 0 (Nat.succ_lt_succ hu) (Nat.succ_pos n)])
  (try rw [hlo K A B n (u + 1) (r + 1) (Nat.succ_lt_succ hu) (Nat.succ_lt_succ hr)])
  (try rw [hlo K A B n (u + 1) (s + 1) (Nat.succ_lt_succ hu) (Nat.succ_lt_succ hs)])
  (try rw [hlo K A B n (u + 1) (u + 1) (Nat.succ_lt_succ hu) (Nat.succ_lt_succ hu)])

theorem q4_mid1 (t r s u : Nat) (ht : t < n) (hr : r < n) (hs : s < n) :
    q4 K (dsum K A B (n + 1)) t r s (n + u) = K.mul (B u u) (q K A t r s) := by
  unfold q4 d4 q d3; dsimp only
  (try rw [hlo K A B n (t + 1) 0 (Nat.succ_lt_succ ht) (Nat.succ_pos n)])
  (try rw [hlo K A B n (t + 1) (r + 1) (Nat.succ_lt_succ ht) (Nat.succ_lt_succ hr)])
  (try rw [hlo K A B n (t + 1) (s + 1) (Nat.succ_lt_succ ht) (Nat.succ_lt_succ hs)])
  (try rw [hlohi K A B n (t + 1) u (Nat.succ_lt_succ ht)])
  (try rw [hlo K A B n (r + 1) 0 (Nat.succ_lt_succ hr) (Nat.succ_pos n)])
  (try rw [hlo K A B n (r + 1) (r + 1) (Nat.succ_lt_succ hr) (Nat.succ_lt_succ hr)])
  (try rw [hlo K A B n (r + 1) (s + 1) (Nat.succ_lt_succ hr) (Nat.succ_lt_succ hs)])
  (try rw [hlohi K A B n (r + 1) u (Nat.succ_lt_succ hr)])
  (try rw [hlo K A B n (s + 1) 0 (Nat.succ_lt_succ hs) (Nat.succ_pos n)])
  (try rw [hlo K A B n (s + 1) (r + 1) (Nat.succ_lt_succ hs) (Nat.succ_lt_succ hr)])
  (try rw [hlo K A B n (s + 1) (s + 1) (Nat.succ_lt_succ hs) (Nat.succ_lt_succ hs)])
  (try rw [hlohi K A B n (s + 1) u (Nat.succ_lt_succ hs)])
  (try rw [hhilo K A B n u 0 (Nat.succ_pos n)])
  (try rw [hhilo K A B n u (r + 1) (Nat.succ_lt_succ hr)])
  (try rw [hhilo K A B n u (s + 1) (Nat.succ_lt_succ hs)])
  (try rw [hhi K A B n u u])
  lib_ring

theorem q4_mid2 (t r s u : Nat) (ht : t < n) (hr : r < n) :
    q4 K (dsum K A B (n + 1)) t r (n + s) (n + u)
      = K.mul (m2 K B s u) (K.add (K.mul (A (t + 1) 0) (A (r + 1) (r + 1))) (K.neg (K.mul (A (t + 1) (r + 1)) (A (r + 1) 0)))) := by
  unfold q4 d4 d3 m2; dsimp only
  (try rw [hlo K A B n (t + 1) 0 (Nat.succ_lt_succ ht) (Nat.succ_pos n)])
  (try rw [hlo K A B n (t + 1) (r + 1) (Nat.succ_lt_succ ht) (Nat.succ_lt_succ hr)])
  (try rw [hlohi K A B n (t + 1) s (Nat.succ_lt_succ ht)])
  (try rw [hlohi K A B n (t + 1) u (Nat.succ_lt_succ ht)])
  (try rw [hlo K A B n (r + 1) 0 (Nat.succ_lt_succ hr) (Nat.succ_pos n)])
  (try rw [hlo K A B n (r + 1) (r + 1) (Nat.succ_lt_succ hr) (Nat.succ_lt_succ hr)])
  (try rw [hlohi K A B n (r + 1) s (Nat.succ_lt_succ hr)])
  (try rw [hlohi K A B n (r + 1) u (Nat.succ_lt_succ hr)])
  (try rw [hhilo K A B n s 0 (Nat.succ_pos n)])
  (try rw [hhilo K A B n s (r + 1) (Nat.succ_lt_succ hr)])
  (try rw [hhi K A B n s s])
  (try rw [hhi K A B n s u])
  (try rw [hhilo K A B n u 0 (Nat.succ_pos n)])
  (try rw [hhilo K A B n u (r + 1) (Nat.succ_lt_succ hr)])
  (try rw [hhi K A B n u s])
  (try rw [hhi K A B n u u])
  lib_ring

theorem q4_hi3 (t r s u : Nat) (ht : t < n) :
    q4 K (dsum K A B (n + 1)) t (n + r) (n + s) (n + u) = K.mul (A (t + 1) 0) (m3 K B r s u) := by
  unfold q4 d4 m3 d3; dsimp only
  (try rw [hlo K A B n (t + 1) 0 (Nat.succ_lt_succ ht) (Nat.succ_pos n)])
  (try rw [hlohi K A B n (t + 1) r (Nat.succ_lt_succ ht)])
  (try rw [hlohi K A B n (t + 1) s (Nat.succ_lt_succ ht)])
  (try rw [hlohi K A B n (t + 1) u (Nat.succ_lt_succ ht)])
  (try rw [hhilo K A B n r 0 (Nat.succ_pos n)])
  (try rw [hhi K A B n r r])
  (try rw [hhi K A B n r s])
  (try rw [hhi K A B n r u])
  (try rw [hhilo K A B n s 0 (Nat.succ_pos n)])
  (try rw [hhi K A B n s r])
  (try rw [hhi K A B n s s])
  (try rw [hhi K A B n s u])
  (try rw [hhilo K A B n u 0 (Nat.succ_pos n)])
  (try rw [hhi K A B n u r])
  (try rw [hhi K A B n u s])
  (try rw [hhi K A B n u u])
  lib_ring

theorem I_mixed (r s : Nat) (hr : r < n) : I K r (n + s) = K.one := LibE5Rec.I_lt K r (n + s) (Nat.lt_of_lt_of_le hr (Nat.le_add_right n s))
theorem I_back (r s : Nat) (hs : s < n) : I K (n + r) s = K.zero := LibE5Rec.I_ge K (n + r) s (Nat.le_trans (Nat.le_of_lt hs) (Nat.le_add_right n r))
theorem I_hh (r s : Nat) : I K (n + r) (n + s) = I K r s := by
  unfold I; rw [LibGS.decide_congr (p := n + r < n + s) (q := r < s) (add_lt_l n r s) (add_lt_r n r s)]

theorem zsum (l : List Nat) (f : Nat → R) (h : ∀ x, f x = K.zero) : sum (toSemi K) f l = K.zero :=
  (sum_ext (toSemi K) _ (fun _ => K.zero) h l).trans (sum_zero (toSemi K) _)

theorem Q4_dsum (m t : Nat) (ht : t < n) :
    Q4 K (dsum K A B (n + 1)) (n + m) t
      = K.add (K.add (K.add (Q4 K A n t) (K.mul (LibMat.trace (toSemi K) m B) (Q3 K A n t)))
          (K.mul (LibCharQuad.e2 K m B) (K.add (K.mul (A (t + 1) 0) (LibMat.trace (toSemi K) n (LibCharQuad.sh A)))
            (K.neg (sum (toSemi K) (fun r => K.mul (A (t + 1) (r + 1)) (A (r + 1) 0)) (rng n))))))
          (K.mul (A (t + 1) 0) (LibE3Rec.e3 K m B)) := by
  unfold Q4
  rw [LibDsumPow.split_nm]
  -- the r < n part
  have zmem : ∀ (l : List Nat) (f : Nat → R), (∀ x, x ∈ l → f x = K.zero) → sum (toSemi K) f l = K.zero :=
    fun l f h => (sum_ext_mem (toSemi K) _ (fun _ => K.zero) l h).trans (sum_zero (toSemi K) _)
  have hlo : sum (toSemi K) (fun r => sum (toSemi K) (fun s => sum (toSemi K) (fun u => K.mul (I K r s) (K.mul (I K s u)
        (q4 K (dsum K A B (n + 1)) t r s u))) (rng (n + m))) (rng (n + m))) (rng n)
      = K.add (K.add (sum (toSemi K) (fun r => sum (toSemi K) (fun s => sum (toSemi K) (fun u => K.mul (I K r s) (K.mul (I K s u) (q4 K A t r s u))) (rng n)) (rng n)) (rng n))
          (K.mul (LibMat.trace (toSemi K) m B) (Q3 K A n t)))
          (K.mul (LibCharQuad.e2 K m B) (K.add (K.mul (A (t + 1) 0) (LibMat.trace (toSemi K) n (LibCharQuad.sh A)))
            (K.neg (sum (toSemi K) (fun r => K.mul (A (t + 1) (r + 1)) (A (r + 1) 0)) (rng n))))) := by
    -- pointwise: three pieces at each r
    refine Eq.trans (sum_ext_mem (toSemi K) _ (fun r => K.add (K.add
        (sum (toSemi K) (fun s => sum (toSemi K) (fun u => K.mul (I K r s) (K.mul (I K s u) (q4 K A t r s u))) (rng n)) (rng n))
        (K.mul (LibMat.trace (toSemi K) m B) (sum (toSemi K) (fun s => K.mul (indK (toSemi K) (decide (r < s))) (q K A t r s)) (rng n))))
        (K.mul (LibCharQuad.e2 K m B) (K.add (K.mul (A (t + 1) 0) (A (r + 1) (r + 1))) (K.neg (K.mul (A (t + 1) (r + 1)) (A (r + 1) 0)))))) _ (fun r hr => by
      have hr' := LibBinom.mem_rng hr
      rw [LibDsumPow.split_nm]
      -- s < n
      have hs1 : sum (toSemi K) (fun s => sum (toSemi K) (fun u => K.mul (I K r s) (K.mul (I K s u) (q4 K (dsum K A B (n + 1)) t r s u))) (rng (n + m))) (rng n)
          = K.add (sum (toSemi K) (fun s => sum (toSemi K) (fun u => K.mul (I K r s) (K.mul (I K s u) (q4 K A t r s u))) (rng n)) (rng n))
              (K.mul (LibMat.trace (toSemi K) m B) (sum (toSemi K) (fun s => K.mul (indK (toSemi K) (decide (r < s))) (q K A t r s)) (rng n))) := by
        refine Eq.trans (sum_ext_mem (toSemi K) _ (fun s => K.add (sum (toSemi K) (fun u => K.mul (I K r s) (K.mul (I K s u) (q4 K A t r s u))) (rng n))
            (K.mul (LibMat.trace (toSemi K) m B) (K.mul (indK (toSemi K) (decide (r < s))) (q K A t r s)))) _ (fun s hs => by
          have hs' := LibBinom.mem_rng hs
          rw [LibDsumPow.split_nm]
          refine congr (congrArg K.add (sum_ext_mem (toSemi K) _ _ _ (fun u hu => by rw [q4_lo K A B n t r s u ht hr' hs' (LibBinom.mem_rng hu)]))) ?_
          refine Eq.trans (sum_ext (toSemi K) _ (fun u => K.mul (B u u) (K.mul (indK (toSemi K) (decide (r < s))) (q K A t r s))) (fun u => by
            rw [I_mixed K n s u hs', q4_mid1 K A B n t r s u ht hr' hs']
            show K.mul (indK (toSemi K) (decide (r < s))) _ = _
            generalize indK (toSemi K) (decide (r < s)) = d; generalize q K A t r s = x; generalize B u u = y; show K.mul d (K.mul K.one (K.mul y x)) = _; lib_ring) _) ?_
          exact (LibSum.sum_mul (toSemi K) _ (fun u => B u u) _).symm)) ?_
        refine (LibSum.sum_add (toSemi K) _ _ _).trans (congr (congrArg K.add rfl) (mul_sum (toSemi K) _ _ _).symm)
      -- s = n + s'
      have hs2 : sum (toSemi K) (fun s => sum (toSemi K) (fun u => K.mul (I K r (n + s)) (K.mul (I K (n + s) u) (q4 K (dsum K A B (n + 1)) t r (n + s) u))) (rng (n + m))) (rng m)
          = K.mul (LibCharQuad.e2 K m B) (K.add (K.mul (A (t + 1) 0) (A (r + 1) (r + 1))) (K.neg (K.mul (A (t + 1) (r + 1)) (A (r + 1) 0)))) := by
        rw [LibE2Minors.e2_minors K m B]; unfold S2m
        refine Eq.trans ?_ (LibSum.sum_mul (toSemi K) _ _ _).symm
        apply sum_ext (toSemi K); intro s
        rw [LibDsumPow.split_nm, zmem _ _ (fun u hu => by
          rw [I_back K n s u (LibBinom.mem_rng hu)]; generalize I K r (n + s) = d; generalize q4 K _ t r (n + s) u = q'; show K.mul d (K.mul K.zero q') = K.zero; lib_ring)]
        refine Eq.trans (K.zero_add _) ?_
        refine Eq.trans ?_ (LibSum.sum_mul (toSemi K) _ _ _).symm
        apply sum_ext (toSemi K); intro u
        rw [I_mixed K n r s hr', I_hh, q4_mid2 K A B n t r s u ht hr']
        unfold I
        generalize indK (toSemi K) (decide (s < u)) = d; generalize m2 K B s u = x
        generalize K.add (K.mul (A (t + 1) 0) (A (r + 1) (r + 1))) (K.neg (K.mul (A (t + 1) (r + 1)) (A (r + 1) 0))) = y
        show K.mul K.one (K.mul d (K.mul x y)) = K.mul (K.mul d x) y; lib_ring
      rw [hs1, hs2])) ?_
    refine (LibSum.sum_add (toSemi K) _ _ _).trans ?_
    refine congr (congrArg K.add ((LibSum.sum_add (toSemi K) _ _ _).trans (congr (congrArg K.add rfl) (mul_sum (toSemi K) _ _ _).symm))) ?_
    refine Eq.trans (mul_sum (toSemi K) _ _ _).symm (congrArg (K.mul _) ?_)
    refine (LibSum.sum_add (toSemi K) _ _ _).trans ?_
    rw [LibSum.sum_neg K]
    exact congr (congrArg K.add (mul_sum (toSemi K) _ _ _).symm) rfl
  have hhi : sum (toSemi K) (fun r => sum (toSemi K) (fun s => sum (toSemi K) (fun u => K.mul (I K (n + r) s) (K.mul (I K s u)
        (q4 K (dsum K A B (n + 1)) t (n + r) s u))) (rng (n + m))) (rng (n + m))) (rng m)
      = K.mul (A (t + 1) 0) (LibE3Rec.e3 K m B) := by
    rw [LibE3Minors.e3_minors K m B]; unfold S3m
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
    rw [I_hh, I_hh, q4_hi3 K A B n t r s u ht]
    generalize I K r s = d1; generalize I K s u = d2; generalize m3 K B r s u = x; generalize A (t + 1) 0 = a
    show _ = K.mul a (K.mul d1 (K.mul d2 x)); lib_ring
  rw [hlo, hhi]

end LibE5Dsum

#print axioms LibE5Dsum.Q4_dsum
#print axioms LibE5Dsum.q4_lo
#print axioms LibE5Dsum.q4_mid1
#print axioms LibE5Dsum.q4_mid2
#print axioms LibE5Dsum.q4_hi3

#print axioms LibE5Dsum.I_mixed
#print axioms LibE5Dsum.I_back
#print axioms LibE5Dsum.I_hh
#print axioms LibE5Dsum.zsum
