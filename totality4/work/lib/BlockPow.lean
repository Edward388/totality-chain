/-
  lib/BlockPow.lean — T46 shared library, cycle 515 (G179): power traces of a block upper-triangular matrix.

  Any commutative ring, M (n+m)×(n+m), M_{n+s, j} = 0 (s < m, j < n), B_{st} = M_{n+s, n+t}:
    block_pow      M^k is also block upper triangular, top-left = (M|_n)^k, bottom-right = B^k
    tr_block_pow   tr M^k = tr (M|_n)^k + tr B^k
  (Block upper-triangular version of DsumPow; together with BlockEuler, local factors and traces are additive/multiplicative over extensions.)
  Lean 4 core only, no axioms.
-/
import lib.CompDiag

namespace LibBlockPow
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibEulerSum LibDsumPow

variable {R : Type} (K : CRing R) (n m : Nat) (M : Nat → Nat → R)
  (hM : ∀ s j, s < m → j < n → M (n + s) j = K.zero)

theorem zsum (f : Nat → R) (l : List Nat) (h : ∀ a, a ∈ l → f a = K.zero) : sum (toSemi K) f l = K.zero :=
  (sum_ext_mem (toSemi K) _ (fun _ => K.zero) l h).trans (sum_zero (toSemi K) _)

include hM in
/-- **Powers of a block upper-triangular matrix.** -/
theorem block_pow : ∀ k,
    (∀ s j, s < m → j < n → mpow (toSemi K) (n + m) M k (n + s) j = K.zero)
    ∧ (∀ i j, i < n → j < n → mpow (toSemi K) (n + m) M k i j = mpow (toSemi K) n M k i j)
    ∧ (∀ s t, s < m → t < m → mpow (toSemi K) (n + m) M k (n + s) (n + t)
        = mpow (toSemi K) m (fun i j => M (n + i) (n + j)) k s t)
  | 0 => by
    refine ⟨fun s j _ hj => ?_, fun i j _ _ => rfl, fun s t _ _ => ?_⟩
    · show indK (toSemi K) (decide (n + s = j)) = K.zero
      rw [decide_eq_false (fun (e : n + s = j) => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hj (e ▸ Nat.le_add_right n s)))]; rfl
    · show indK (toSemi K) (decide (n + s = n + t)) = indK (toSemi K) (decide (s = t))
      rw [LibGS.decide_congr (p := n + s = n + t) (q := s = t) (add_cancel n s t) (fun h => by rw [h])]
  | k + 1 => by
    have ⟨ha, hb, hc⟩ := block_pow k
    refine ⟨fun s j hs hj => ?_, fun i j hi hj => ?_, fun s t hs ht => ?_⟩
    · show sum (toSemi K) (fun l => K.mul (mpow (toSemi K) (n + m) M k (n + s) l) (M l j)) (rng (n + m)) = K.zero
      rw [split_nm, zsum K _ (rng n) (fun l hl => by rw [ha s l hs (LibBinom.mem_rng hl)]; lib_ring),
        zsum K _ (rng m) (fun t ht => by rw [hM t j (LibBinom.mem_rng ht) hj]; lib_ring)]
      show K.add K.zero K.zero = K.zero; lib_ring
    · show sum (toSemi K) (fun l => K.mul (mpow (toSemi K) (n + m) M k i l) (M l j)) (rng (n + m))
        = sum (toSemi K) (fun l => K.mul (mpow (toSemi K) n M k i l) (M l j)) (rng n)
      rw [split_nm, zsum K _ (rng m) (fun t ht => by rw [hM t j (LibBinom.mem_rng ht) hj]; lib_ring),
        sum_ext_mem (toSemi K) _ (fun l => K.mul (mpow (toSemi K) n M k i l) (M l j)) (rng n)
          (fun l hl => by rw [hb i l hi (LibBinom.mem_rng hl)])]
      show K.add _ K.zero = _; lib_ring
    · show sum (toSemi K) (fun l => K.mul (mpow (toSemi K) (n + m) M k (n + s) l) (M l (n + t))) (rng (n + m))
        = sum (toSemi K) (fun u => K.mul (mpow (toSemi K) m (fun i j => M (n + i) (n + j)) k s u) (M (n + u) (n + t))) (rng m)
      rw [split_nm, zsum K _ (rng n) (fun l hl => by rw [ha s l hs (LibBinom.mem_rng hl)]; lib_ring),
        sum_ext_mem (toSemi K) (fun u => K.mul (mpow (toSemi K) (n + m) M k (n + s) (n + u)) (M (n + u) (n + t)))
          (fun u => K.mul (mpow (toSemi K) m (fun i j => M (n + i) (n + j)) k s u) (M (n + u) (n + t))) (rng m)
          (fun u hu => by rw [hc s u hs (LibBinom.mem_rng hu)])]
      show K.add K.zero _ = _; lib_ring

include hM in
/-- **tr M^k = tr (M|_n)^k + tr B^k.** -/
theorem tr_block_pow (k : Nat) :
    trace (toSemi K) (n + m) (mpow (toSemi K) (n + m) M k)
      = K.add (trace (toSemi K) n (mpow (toSemi K) n M k)) (trace (toSemi K) m (mpow (toSemi K) m (fun i j => M (n + i) (n + j)) k)) := by
  have ⟨_, hb, hc⟩ := block_pow K n m M hM k
  show sum (toSemi K) (fun i => mpow (toSemi K) (n + m) M k i i) (rng (n + m)) = _
  rw [split_nm, sum_ext_mem (toSemi K) _ (fun i => mpow (toSemi K) n M k i i) (rng n)
      (fun i hi => hb i i (LibBinom.mem_rng hi) (LibBinom.mem_rng hi)),
    sum_ext_mem (toSemi K) (fun t => mpow (toSemi K) (n + m) M k (n + t) (n + t))
      (fun t => mpow (toSemi K) m (fun i j => M (n + i) (n + j)) k t t) (rng m)
      (fun t ht => hc t t (LibBinom.mem_rng ht) (LibBinom.mem_rng ht))]
  rfl

end LibBlockPow

#print axioms LibBlockPow.block_pow
#print axioms LibBlockPow.tr_block_pow

#print axioms LibBlockPow.zsum
