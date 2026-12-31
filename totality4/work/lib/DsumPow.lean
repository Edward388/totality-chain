/-
  lib/DsumPow.lean — T46 shared library, cycle 456 (G124): powers and traces of direct sums.

  Any commutative ring, A (n×n), B (m×m), A ⊕ B = EulerSum.dsum:
    split_nm      Σ_{i<n+m} f i = Σ_{i<n} f i + Σ_{t<m} f (n + t)
    dsum_mul      (P ⊕ Q)(A ⊕ B) = PA ⊕ QB          (i, j < n+m)
    dsum_pow      (A ⊕ B)^k = A^k ⊕ B^k             (i, j < n+m)
    tr_dsum       tr (P ⊕ Q) = tr P + tr Q
    tr_dsum_pow   tr (A ⊕ B)^k = tr A^k + tr B^k     (power sums of a direct-sum representation = sum)
  Lean 4 core only, no axioms.
-/
import lib.TensorSatake2

namespace LibDsumPow
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibEulerSum

variable {R : Type} (K : CRing R)

theorem split_nm (n m : Nat) (f : Nat → R) :
    sum (toSemi K) f (rng (n + m)) = K.add (sum (toSemi K) f (rng n)) (sum (toSemi K) (fun t => f (n + t)) (rng m)) := by
  rw [rng_add, sum_append, sum_map]; rfl

theorem dsum_lo (P Q : Nat → Nat → R) (n i j : Nat) (hi : i < n) (hj : j < n) : dsum K P Q n i j = P i j := by
  show cond (Nat.blt i n) (cond (Nat.blt j n) (P i j) K.zero) _ = _
  rw [LibDetAlt.blt_true hi, LibDetAlt.blt_true hj]; rfl

theorem dsum_hi (P Q : Nat → Nat → R) (n i j : Nat) : dsum K P Q n (n + i) (n + j) = Q i j := by
  show cond (Nat.blt (n + i) n) _ (cond (Nat.blt (n + j) n) K.zero (Q (n + i - n) (n + j - n))) = _
  rw [LibDetAlt.blt_false (Nat.le_add_right n i), LibDetAlt.blt_false (Nat.le_add_right n j),
    LibNatSub.add_sub_l, LibNatSub.add_sub_l]; rfl

theorem dsum_lohi (P Q : Nat → Nat → R) (n i j : Nat) (hi : i < n) : dsum K P Q n i (n + j) = K.zero := by
  show cond (Nat.blt i n) (cond (Nat.blt (n + j) n) _ K.zero) _ = _
  rw [LibDetAlt.blt_true hi, LibDetAlt.blt_false (Nat.le_add_right n j)]; rfl

theorem dsum_hilo (P Q : Nat → Nat → R) (n i j : Nat) (hj : j < n) : dsum K P Q n (n + i) j = K.zero := by
  show cond (Nat.blt (n + i) n) _ (cond (Nat.blt j n) K.zero _) = _
  rw [LibDetAlt.blt_false (Nat.le_add_right n i), LibDetAlt.blt_true hj]; rfl

/-- Split by whether the row index is outside or inside n. -/
theorem lt_or_add (n i : Nat) (h : i < n + m) : i < n ∨ ∃ t, t < m ∧ i = n + t := by
  cases Nat.decLt i n with
  | isTrue hl => exact Or.inl hl
  | isFalse hl =>
    obtain ⟨t, ht⟩ := LibNatSub.le_ex (Nat.le_of_not_lt hl)
    refine Or.inr ⟨t, ?_, ht⟩
    rw [ht] at h; exact Nat.lt_of_add_lt_add_left h

theorem dsum_mul (P Q A B : Nat → Nat → R) (n m i j : Nat) (hi : i < n + m) (hj : j < n + m) :
    mmul (toSemi K) (n + m) (dsum K P Q n) (dsum K A B n) i j = dsum K (mmul (toSemi K) n P A) (mmul (toSemi K) m Q B) n i j := by
  show sum (toSemi K) (fun l => K.mul (dsum K P Q n i l) (dsum K A B n l j)) (rng (n + m)) = _
  rw [split_nm]
  rcases lt_or_add n i (m := m) hi with hi' | ⟨s, hs, rfl⟩ <;> rcases lt_or_add n j (m := m) hj with hj' | ⟨t, ht, rfl⟩
  · refine Eq.trans ?_ (dsum_lo K (mmul (toSemi K) n P A) (mmul (toSemi K) m Q B) n i j hi' hj').symm
    rw [sum_ext_mem (toSemi K) _ (fun l => K.mul (P i l) (A l j)) (rng n) (fun l hl => by
        rw [dsum_lo K P Q n i l hi' (LibBinom.mem_rng hl), dsum_lo K A B n l j (LibBinom.mem_rng hl) hj']),
      sum_ext (toSemi K) (fun t => K.mul (dsum K P Q n i (n + t)) (dsum K A B n (n + t) j)) (fun _ => K.zero)
        (fun t => by rw [dsum_lohi K P Q n i t hi']; lib_ring),
      show sum (toSemi K) (fun _ => K.zero) (rng m) = K.zero from sum_zero (toSemi K) _]
    show K.add (sum (toSemi K) (fun l => K.mul (P i l) (A l j)) (rng n)) K.zero = sum (toSemi K) (fun l => K.mul (P i l) (A l j)) (rng n)
    lib_ring
  · refine Eq.trans ?_ (dsum_lohi K (mmul (toSemi K) n P A) (mmul (toSemi K) m Q B) n i t hi').symm
    rw [sum_ext_mem (toSemi K) _ (fun _ => K.zero) (rng n) (fun l hl => by
        rw [dsum_lohi K A B n l t (LibBinom.mem_rng hl)]; lib_ring),
      sum_ext (toSemi K) (fun t' => K.mul (dsum K P Q n i (n + t')) (dsum K A B n (n + t') (n + t))) (fun _ => K.zero)
        (fun t' => by rw [dsum_lohi K P Q n i t' hi']; lib_ring),
      show sum (toSemi K) (fun _ => K.zero) (rng n) = K.zero from sum_zero (toSemi K) _,
      show sum (toSemi K) (fun _ => K.zero) (rng m) = K.zero from sum_zero (toSemi K) _]
    lib_ring
  · refine Eq.trans ?_ (dsum_hilo K (mmul (toSemi K) n P A) (mmul (toSemi K) m Q B) n s j hj').symm
    rw [sum_ext_mem (toSemi K) _ (fun _ => K.zero) (rng n) (fun l hl => by
        rw [dsum_hilo K P Q n s l (LibBinom.mem_rng hl)]; lib_ring),
      sum_ext (toSemi K) (fun t' => K.mul (dsum K P Q n (n + s) (n + t')) (dsum K A B n (n + t') j)) (fun _ => K.zero)
        (fun t' => by rw [dsum_hilo K A B n t' j hj']; lib_ring),
      show sum (toSemi K) (fun _ => K.zero) (rng n) = K.zero from sum_zero (toSemi K) _,
      show sum (toSemi K) (fun _ => K.zero) (rng m) = K.zero from sum_zero (toSemi K) _]
    lib_ring
  · refine Eq.trans ?_ (dsum_hi K (mmul (toSemi K) n P A) (mmul (toSemi K) m Q B) n s t).symm
    rw [sum_ext_mem (toSemi K) _ (fun _ => K.zero) (rng n) (fun l hl => by
        rw [dsum_hilo K P Q n s l (LibBinom.mem_rng hl)]; lib_ring),
      sum_ext (toSemi K) (fun t' => K.mul (dsum K P Q n (n + s) (n + t')) (dsum K A B n (n + t') (n + t))) (fun t' => K.mul (Q s t') (B t' t))
        (fun t' => by rw [dsum_hi K P Q n s t', dsum_hi K A B n t' t]),
      show sum (toSemi K) (fun _ => K.zero) (rng n) = K.zero from sum_zero (toSemi K) _]
    show K.add K.zero (sum (toSemi K) (fun t' => K.mul (Q s t') (B t' t)) (rng m)) = sum (toSemi K) (fun t' => K.mul (Q s t') (B t' t)) (rng m)
    lib_ring

theorem dsum_pow (A B : Nat → Nat → R) (n m : Nat) : ∀ k i j, i < n + m → j < n + m →
    mpow (toSemi K) (n + m) (dsum K A B n) k i j = dsum K (mpow (toSemi K) n A k) (mpow (toSemi K) m B k) n i j
  | 0, i, j, hi, hj => by
    show indK (toSemi K) (decide (i = j)) = _
    rcases lt_or_add n i (m := m) hi with hi' | ⟨s, hs, rfl⟩ <;> rcases lt_or_add n j (m := m) hj with hj' | ⟨t, ht, rfl⟩
    · exact (dsum_lo K (mpow (toSemi K) n A 0) (mpow (toSemi K) m B 0) n i j hi' hj').symm
    · refine Eq.trans ?_ (dsum_lohi K (mpow (toSemi K) n A 0) (mpow (toSemi K) m B 0) n i t hi').symm
      rw [decide_eq_false (fun (e : i = n + t) => Nat.lt_irrefl _
        (Nat.lt_of_lt_of_le hi' (e ▸ Nat.le_add_right n t)))]; rfl
    · refine Eq.trans ?_ (dsum_hilo K (mpow (toSemi K) n A 0) (mpow (toSemi K) m B 0) n s j hj').symm
      rw [decide_eq_false (fun (e : n + s = j) => Nat.lt_irrefl _
        (Nat.lt_of_lt_of_le hj' (e ▸ Nat.le_add_right n s)))]; rfl
    · refine Eq.trans ?_ (dsum_hi K (mpow (toSemi K) n A 0) (mpow (toSemi K) m B 0) n s t).symm
      rw [LibGS.decide_congr (p := n + s = n + t) (q := s = t) (add_cancel n s t) (fun h => by rw [h])]; rfl
  | k + 1, i, j, hi, hj => by
    show mmul (toSemi K) (n + m) (mpow (toSemi K) (n + m) (dsum K A B n) k) (dsum K A B n) i j = _
    refine Eq.trans (LibAdj.mmul_congr_l K (n + m) _ (dsum K (mpow (toSemi K) n A k) (mpow (toSemi K) m B k) n) _ i j
      (fun l hl => dsum_pow A B n m k i l hi hl)) ?_
    exact dsum_mul K _ _ A B n m i j hi hj

theorem tr_dsum (P Q : Nat → Nat → R) (n m : Nat) :
    trace (toSemi K) (n + m) (dsum K P Q n) = K.add (trace (toSemi K) n P) (trace (toSemi K) m Q) := by
  show sum (toSemi K) (fun i => dsum K P Q n i i) (rng (n + m)) = _
  rw [split_nm, sum_ext_mem (toSemi K) _ (fun i => P i i) (rng n) (fun i hi => dsum_lo K P Q n i i (LibBinom.mem_rng hi) (LibBinom.mem_rng hi)),
    sum_ext (toSemi K) (fun t => dsum K P Q n (n + t) (n + t)) (fun t => Q t t) (fun t => dsum_hi K P Q n t t)]; rfl

/-- **tr (A ⊕ B)^k = tr A^k + tr B^k.** -/
theorem tr_dsum_pow (A B : Nat → Nat → R) (n m k : Nat) :
    trace (toSemi K) (n + m) (mpow (toSemi K) (n + m) (dsum K A B n) k)
      = K.add (trace (toSemi K) n (mpow (toSemi K) n A k)) (trace (toSemi K) m (mpow (toSemi K) m B k)) := by
  refine Eq.trans ?_ (tr_dsum K (mpow (toSemi K) n A k) (mpow (toSemi K) m B k) n m)
  exact sum_ext_mem (toSemi K) _ _ (rng (n + m)) (fun i hi =>
    dsum_pow K A B n m k i i (LibBinom.mem_rng hi) (LibBinom.mem_rng hi))

end LibDsumPow

#print axioms LibDsumPow.dsum_mul
#print axioms LibDsumPow.dsum_pow
#print axioms LibDsumPow.tr_dsum_pow

#print axioms LibDsumPow.split_nm
#print axioms LibDsumPow.dsum_lo
#print axioms LibDsumPow.dsum_hi
#print axioms LibDsumPow.dsum_lohi
#print axioms LibDsumPow.dsum_hilo
#print axioms LibDsumPow.lt_or_add
#print axioms LibDsumPow.tr_dsum
