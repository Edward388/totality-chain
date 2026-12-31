/-
  lib/DetRankOne.lean — T46 shared library, cycle 349 (G25): matrix determinant lemma.

    det_one          det 1 X = X₀₀
    det_rank_one     det n (I + v uᵀ) = 1 + Σ_{i<n} v_i u_i
  (T = [[I, −u], [vᵀ, 1]] of size (n+1)×(n+1): subtracting Σ v_i (row i) from row n gives [[I, −u], [0, 1 + vᵀu]] (DetDep.det_sub_comb, DetBlock);
   column operations on Tᵀ (DetKernel.colop, det_E = 1) give [[I + v uᵀ, v], [0, 1]].)
  Lean 4 core only, no axioms.
-/
import lib.NormForm

namespace LibDetRankOne
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibDetDep

variable {R : Type} (K : CRing R)

theorem det_one (X : Nat → Nat → R) : det K 1 X = X 0 0 := by
  show K.add (K.mul (K.mul (sg K 0) (X 0 0)) K.one) K.zero = X 0 0
  show K.add (K.mul (K.mul K.one (X 0 0)) K.one) K.zero = X 0 0
  lib_ring

theorem sum_snoc (f : Nat → R) (n : Nat) : sum (toSemi K) f (rng (n + 1)) = K.add (sum (toSemi K) f (rng n)) (f n) := by
  show sum (toSemi K) f (rng n ++ [n]) = _
  rw [sum_append (toSemi K)]; show K.add _ (K.add (f n) K.zero) = _; lib_ring

variable (n : Nat) (u v : Nat → R)

def T : Nat → Nat → R := fun i j =>
  cond (Nat.blt i n) (cond (Nat.blt j n) (idM K i j) (K.neg (u i))) (cond (Nat.blt j n) (v j) K.one)

theorem T_ii {i j : Nat} (hi : i < n) (hj : j < n) : T K n u v i j = idM K i j := by
  show cond (Nat.blt i n) _ _ = _; rw [LibDetAlt.blt_true hi, LibDetAlt.blt_true hj]; rfl
theorem T_in {i : Nat} (hi : i < n) : T K n u v i n = K.neg (u i) := by
  show cond (Nat.blt i n) _ _ = _; rw [LibDetAlt.blt_true hi, LibDetAlt.blt_false (Nat.le_refl n)]; rfl
theorem T_nj {j : Nat} (hj : j < n) : T K n u v n j = v j := by
  show cond (Nat.blt n n) _ _ = _; rw [LibDetAlt.blt_false (Nat.le_refl n), LibDetAlt.blt_true hj]; rfl
theorem T_nn : T K n u v n n = K.one := by
  show cond (Nat.blt n n) _ _ = _; rw [LibDetAlt.blt_false (Nat.le_refl n)]; rfl

/-- det T = 1 + Σ v_i u_i. -/
theorem det_T : det K (n + 1) (T K n u v) = K.add K.one (sum (toSemi K) (fun i => K.mul (v i) (u i)) (rng n)) := by
  let c : Nat → R := fun i => cond (Nat.blt i n) (v i) K.zero
  have hcn : c n = K.zero := by show cond (Nat.blt n n) _ _ = _; rw [LibDetAlt.blt_false (Nat.le_refl n)]; rfl
  have hc : ∀ i, i < n → c i = v i := fun i hi => by show cond (Nat.blt i n) _ _ = _; rw [LibDetAlt.blt_true hi]; rfl
  have e := det_sub_comb K (n + 1) (T K n u v) n (Nat.lt_succ_self n) c hcn (n + 1) (Nat.le_refl _)
  rw [← e]
  -- comb only touches the first n rows
  have hcomb : ∀ j, comb K (T K n u v) c (n + 1) j = sum (toSemi K) (fun i => K.mul (v i) (T K n u v i j)) (rng n) := by
    intro j
    show sum (toSemi K) _ (rng (n + 1)) = _
    rw [sum_snoc, hcn]
    rw [sum_ext_mem (toSemi K) _ (fun i => K.mul (v i) (T K n u v i j)) (rng n) (fun i hi => by
      show K.mul (c i) _ = _; rw [hc i (LibBinom.mem_rng hi)])]
    show K.add _ (K.mul K.zero _) = _; lib_ring
  let T' := setRow (T K n u v) n (fun j => K.add (T K n u v n j) (K.neg (comb K (T K n u v) c (n + 1) j)))
  have hT'n : ∀ j, j < n → T' n j = K.zero := by
    intro j hj
    show setRow _ n _ n j = _
    rw [setRow_k, hcomb, T_nj K n u v hj]
    rw [sum_ext_mem (toSemi K) _ (fun i => K.mul (indK (toSemi K) (decide (i = j))) (v i)) (rng n) (fun i hi => by
      rw [T_ii K n u v (LibBinom.mem_rng hi) hj]; show K.mul (v i) (indK (toSemi K) (decide (i = j))) = _; exact K.mul_comm _ _)]
    rw [LibDetKernel.pick_rng K n j hj v]; lib_ring
  have hblock := LibDetBlock.det_block K 1 n T' (fun i j hi him hj => by
    have : i = n := Nat.le_antisymm (Nat.le_of_lt_succ him) hi
    rw [this]; exact hT'n j hj)
  show det K (n + 1) T' = _
  rw [hblock, det_one]
  have h1 : det K n T' = K.one := by
    rw [← det_ident K n]
    exact det_ext K n _ _ (fun i j hi hj => by
      show setRow _ n _ i j = _
      rw [setRow_o _ n _ i j (Nat.ne_of_lt hi), T_ii K n u v hi hj])
  rw [h1]
  show K.mul K.one (setRow _ n _ (n + 0) (n + 0)) = _
  rw [show n + 0 = n from rfl, setRow_k, hcomb, T_nn]
  rw [sum_ext_mem (toSemi K) _ (fun i => K.neg (K.mul (v i) (u i))) (rng n) (fun i hi => by
    rw [T_in K n u v (LibBinom.mem_rng hi)]; lib_ring)]
  have : sum (toSemi K) (fun i => K.neg (K.mul (v i) (u i))) (rng n)
      = K.mul (K.neg K.one) (sum (toSemi K) (fun i => K.mul (v i) (u i)) (rng n)) := by
    refine Eq.trans ?_ (mul_sum (toSemi K) _ _ _).symm
    apply sum_ext (toSemi K); intro i; show _ = K.mul (K.neg K.one) _; lib_ring
  rw [this]; lib_ring

/-- **det (I + v uᵀ) = 1 + Σ v_i u_i.** -/
theorem det_rank_one :
    det K n (fun i k => K.add (idM K i k) (K.mul (v i) (u k))) = K.add K.one (sum (toSemi K) (fun i => K.mul (v i) (u i)) (rng n)) := by
  let U : Nat → Nat → R := fun i j => T K n u v j i
  let w : Nat → R := fun k => cond (Nat.blt k n) (u k) K.one
  have hwn : w n = K.one := by show cond (Nat.blt n n) _ _ = _; rw [LibDetAlt.blt_false (Nat.le_refl n)]; rfl
  have hwk : ∀ k, k < n → w k = u k := fun k hk => by show cond (Nat.blt k n) _ _ = _; rw [LibDetAlt.blt_true hk]; rfl
  let B := mmul (toSemi K) (n + 1) U (setRow (idM K) n w)
  have hdB : det K (n + 1) B = det K (n + 1) (T K n u v) := by
    show det K (n + 1) (mmul (toSemi K) (n + 1) U (setRow (idM K) n w)) = _
    rw [LibDetMul.det_mul, LibDetKernel.det_E K (n + 1) n (Nat.lt_succ_self n) w, hwn, LibDetCol.tr K (T K n u v) (n + 1)]; lib_ring
  have hB : ∀ i k, k < n + 1 → B i k = K.add (U i k) (K.mul (U i n) (K.add (w k) (K.neg (idM K n k)))) :=
    fun i k hk => LibDetKernel.colop K (n + 1) U n w i k hk (Nat.lt_succ_self n)
  have hnk : ∀ k, k < n → idM K n k = K.zero := fun k hk => by
    show indK (toSemi K) (decide (n = k)) = K.zero; rw [decide_eq_false (fun e => Nat.ne_of_gt hk e)]; rfl
  have hnn : idM K n n = K.one := by show indK (toSemi K) (decide (n = n)) = K.one; rw [decide_eq_true rfl]; rfl
  have hblock := LibDetBlock.det_block K 1 n B (fun i k hi him hk => by
    have : i = n := Nat.le_antisymm (Nat.le_of_lt_succ him) hi
    rw [this, hB n k (Nat.lt_succ_of_lt hk), hwk k hk, hnk k hk]
    show K.add (T K n u v k n) (K.mul (T K n u v n n) _) = K.zero
    rw [T_in K n u v hk, T_nn]; lib_ring)
  rw [← det_T K n u v, ← hdB, hblock, det_one]
  show _ = K.mul _ (B (n + 0) (n + 0))
  rw [show n + 0 = n from rfl, hB n n (Nat.lt_succ_self n), hwn, hnn]
  show _ = K.mul _ (K.add (T K n u v n n) (K.mul (T K n u v n n) (K.add K.one (K.neg K.one))))
  rw [T_nn]
  have : det K n (fun i k => K.add (idM K i k) (K.mul (v i) (u k))) = det K n B := det_ext K n _ _ (fun i k hi hk => by
    rw [hB i k (Nat.lt_succ_of_lt hk), hwk k hk, hnk k hk]
    show _ = K.add (T K n u v k i) (K.mul (T K n u v n i) (K.add (u k) (K.neg K.zero)))
    rw [T_ii K n u v hk hi, T_nj K n u v hi]
    show K.add (indK (toSemi K) (decide (i = k))) _ = K.add (indK (toSemi K) (decide (k = i))) _
    cases Nat.decEq i k with
    | isTrue e => rw [e]; lib_ring
    | isFalse e => rw [decide_eq_false e, decide_eq_false (fun h => e h.symm)]; lib_ring)
  rw [this]; lib_ring

end LibDetRankOne

#print axioms LibDetRankOne.det_one
#print axioms LibDetRankOne.det_T
#print axioms LibDetRankOne.det_rank_one

#print axioms LibDetRankOne.sum_snoc
#print axioms LibDetRankOne.T_ii
#print axioms LibDetRankOne.T_in
#print axioms LibDetRankOne.T_nj
#print axioms LibDetRankOne.T_nn
