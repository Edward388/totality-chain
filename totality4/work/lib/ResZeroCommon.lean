/-
  lib/ResZeroCommon.lean — T46 shared library: a vanishing resultant gives a common-factor relation.
  Over a field (decidable equality, no zero divisors, inverses), for f monic of degree m' + 1 and deg g ≤ n:
    Res_n(f, g) = 0  ⇒  ∃ u, v with |u| = n, |v| = m' + 1, v ≠ 0 and u f + v g = 0
  (so f divides v g with deg v < deg f).  A row dependence of the Sylvester matrix (lib/DetKernel2.ker) is read
  as the coefficients of u and v (lib/ResMulFirstAll.cf_mulP_zs); v = 0 would force u f = 0, hence u = 0
  (lib/MonicDeg.monic_zero), contradicting the nonzero dependence.
    vl, len_vl, cf_vl       the list (x_0, …, x_(n−1))
    sylv_col_sum            Σ_i x_i S_(i,c) = cf (u f + v g) c
    res_zero_common         the theorem
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ResMulFirstAll
import lib.DetKernel2

namespace LibResZeroCommon
open DetChain LibRing LibSum LibSemi LibDet LibPoly LibDetPolyList LibSylvRes LibResTop LibCfMul LibResMulFirstAll

variable {R : Type} (K : CRing R)

def vl : (Nat → R) → Nat → List R
  | _, 0 => []
  | x, n + 1 => x 0 :: vl (fun i => x (i + 1)) n

theorem len_vl : ∀ (x : Nat → R) (n : Nat), (vl x n).length = n
  | _, 0 => rfl
  | x, n + 1 => congrArg Nat.succ (len_vl (fun i => x (i + 1)) n)

theorem cf_vl : ∀ (n : Nat) (x : Nat → R) (i : Nat), i < n → cf K (vl x n) i = x i
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, _, 0, _ => rfl
  | n + 1, x, i + 1, h => cf_vl n (fun i => x (i + 1)) i (Nat.lt_of_succ_lt_succ h)

theorem row_f (n : Nat) (f g : List R) (i c : Nat) (hi : i < n) : sylv K n f g i c = cf K (zeros K i ++ f) c := by
  show cf K (cond (Nat.blt i n) (zeros K i ++ f) (zeros K (i - n) ++ g)) c = _
  rw [blt_true hi]; rfl

theorem row_g (n : Nat) (f g : List R) (j c : Nat) : sylv K n f g (n + j) c = cf K (zeros K j ++ g) c := by
  show cf K (cond (Nat.blt (n + j) n) (zeros K (n + j) ++ f) (zeros K (n + j - n) ++ g)) c = _
  rw [blt_false, add_sub_left']; rfl

theorem sylv_col_sum (n m : Nat) (f g : List R) (x : Nat → R) (c : Nat) :
    sum (toSemi K) (fun i => K.mul (x i) (sylv K n f g i c)) (rng (n + m))
      = cf K (addP K (mulP K (vl x n) f) (mulP K (vl (fun j => x (n + j)) m) g)) c := by
  rw [cf_addP, cf_mulP_zs, cf_mulP_zs, len_vl, len_vl, sum_rng_add]
  refine congr (congrArg K.add (sum_ext_mem (toSemi K) _ _ _ (fun i hi => ?_))) (sum_ext_mem (toSemi K) _ _ _ (fun j hj => ?_))
  · have hi' := LibBinom.mem_rng hi
    show K.mul (x i) (sylv K n f g i c) = K.mul (cf K (vl x n) i) (cf K (zeros K i ++ f) c)
    rw [row_f K n f g i c hi', cf_vl K n x i hi']
  · have hj' := LibBinom.mem_rng hj
    show K.mul (x (n + j)) (sylv K n f g (n + j) c) = K.mul (cf K (vl (fun j => x (n + j)) m) j) (cf K (zeros K j ++ g) c)
    rw [row_g, cf_vl K m (fun j => x (n + j)) j hj']

variable [DecidableEq R] (hK : NoZD K) (h10 : K.one ≠ K.zero) (inv : R → R) (hinv : ∀ a, a ≠ K.zero → K.mul a (inv a) = K.one)

include hK h10 hinv in
/-- **Res_n(f, g) = 0 over a field ⇒ u f + v g = 0 with v ≠ 0 and deg v < deg f.** -/
theorem res_zero_common (n m' : Nat) (f g : List R) (hf : f.length = m' + 2) (hm : cf K f (m' + 1) = K.one)
    (hg : g.length ≤ n + 1) (hR : det K (n + (m' + 1)) (sylv K n f g) = K.zero) :
    ∃ u v : List R, u.length = n ∧ v.length = m' + 1 ∧ (∃ j, j < m' + 1 ∧ cf K v j ≠ K.zero)
      ∧ ∀ c, cf K (addP K (mulP K u f) (mulP K v g)) c = K.zero := by
  obtain ⟨x, ⟨k, hk, hxk⟩, hx⟩ := LibDetKernel2.ker K hK h10 inv hinv (n + (m' + 1)) (sylv K n f g) hR
  -- every column sum vanishes (columns ≥ n + m' + 1 are zero)
  have hall : ∀ c, cf K (addP K (mulP K (vl x n) f) (mulP K (vl (fun j => x (n + j)) (m' + 1)) g)) c = K.zero := by
    intro c
    rw [← sylv_col_sum]
    cases Nat.lt_or_ge c (n + (m' + 1)) with
    | inl hc => exact hx c hc
    | inr hc =>
      refine LibResMulB.sum_none K _ _ (fun i hi => ?_)
      cases Nat.lt_or_ge i n with
      | inl hin =>
        rw [row_f K n f g i c hin, cf_ge K _ c (by
          rw [len_zeros_app, hf]
          exact Nat.le_trans (Nat.le_trans (Nat.le_of_eq (by lib_nat)) (Nat.add_le_add_right hin (m' + 1))) hc)]
        lib_ring
      | inr hin =>
        obtain ⟨j, hj⟩ := Nat.le.dest hin
        rw [← hj] at hi
        have hjm : j < m' + 1 := Nat.lt_of_add_lt_add_left hi
        rw [← hj, row_g, cf_ge K _ c (by
          rw [len_zeros_app]
          exact Nat.le_trans (Nat.le_trans (Nat.add_le_add_left hg j) (Nat.le_of_eq (by lib_nat)))
            (Nat.le_trans (Nat.add_le_add_left hjm n) (Nat.le_trans (Nat.le_of_eq (by lib_nat)) hc)))]
        lib_ring
  refine ⟨vl x n, vl (fun j => x (n + j)) (m' + 1), len_vl _ _, len_vl _ _, ?_, hall⟩
  cases LibDetKernel2.find_nz K (fun j => cf K (vl (fun j => x (n + j)) (m' + 1)) j) (m' + 1) with
  | inr h => exact h
  | inl h0 =>
    exfalso
    have hv : ∀ c, cf K (mulP K (vl (fun j => x (n + j)) (m' + 1)) g) c = K.zero := fun c => by
      rw [cf_mulP_zs, len_vl]
      exact LibResMulB.sum_none K _ _ (fun i hi => by
        show K.mul (cf K (vl (fun j => x (n + j)) (m' + 1)) i) _ = K.zero
        rw [h0 i hi]; lib_ring)
    have hu : ∀ c, cf K (mulP K f (vl x n)) c = K.zero := fun c => by
      have e := hall c
      rw [cf_addP, hv c] at e
      rw [cf_mulP_comm]
      calc _ = K.add (cf K (mulP K (vl x n) f) c) K.zero := by lib_ring
        _ = K.zero := e
    have hu0 := LibMonicDeg.monic_zero K m' f (vl x n) hf hm hu
    cases Nat.lt_or_ge k n with
    | inl hkn => exact hxk ((cf_vl K n x k hkn).symm.trans (hu0 k))
    | inr hkn =>
      obtain ⟨j, hj⟩ := Nat.le.dest hkn
      rw [← hj] at hk hxk
      have hjm : j < m' + 1 := Nat.lt_of_add_lt_add_left hk
      exact hxk ((cf_vl K (m' + 1) (fun j => x (n + j)) j hjm).symm.trans (h0 j hjm))

end LibResZeroCommon

#print axioms LibResZeroCommon.len_vl
#print axioms LibResZeroCommon.cf_vl
#print axioms LibResZeroCommon.row_f
#print axioms LibResZeroCommon.row_g
#print axioms LibResZeroCommon.sylv_col_sum
#print axioms LibResZeroCommon.res_zero_common
