/-
  lib/D3Rows.lean — T46 shared library, cycle 650 (G445a): cubic perturbation coefficient = sum of three-row-replacement determinants.

  Any commutative ring (DetPoly.D):
    T3        Σ_{r<s<u} det(A with rows r, s, u replaced by those of B)
    T3_split  T3(n+1) = Σ_j sg_j B₀ⱼ T2(minor) + Σ_j sg_j A₀ⱼ T3(minor)
    D3_rows   D₃(A, B, 0) = T3 A B
  Lean 4 core only, no axioms.
-/
import lib.PermRows4

namespace LibD3Rows
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibDetPoly LibDetDep LibCharCoef LibTwoRow LibD2Rows

variable {R : Type} (K : CRing R)

def I (r s : Nat) : R := indK (toSemi K) (decide (r < s))

def S3 (A : Nat → Nat → R) (r s u : Nat) (x y z : Nat → R) : Nat → Nat → R := setRow (setRow (setRow A r x) s y) u z

def T3 (n : Nat) (A B : Nat → Nat → R) : R :=
  sum (toSemi K) (fun r => sum (toSemi K) (fun s => sum (toSemi K) (fun u =>
    K.mul (I K r s) (K.mul (I K s u) (det K n (S3 A r s u (B r) (B s) (B u))))) (rng n)) (rng n)) (rng n)

theorem I_succ (r s : Nat) : I K (r + 1) (s + 1) = I K r s := by
  unfold I; rw [LibGS.decide_congr (p := r + 1 < s + 1) (q := r < s) Nat.lt_of_succ_lt_succ Nat.succ_lt_succ]
theorem I_zero (r : Nat) : I K r 0 = K.zero := by unfold I; rw [decide_eq_false (Nat.not_lt_zero _)]; rfl
theorem I_0s (s : Nat) : I K 0 (s + 1) = K.one := by unfold I; rw [decide_eq_true (Nat.succ_pos s)]; rfl

/-- Sum splitting off the first element (0): if the 0-th term is 0, only the rest remains. -/
theorem split_drop (n : Nat) (f : Nat → R) (h0 : f 0 = K.zero) :
    sum (toSemi K) f (rng (n + 1)) = sum (toSemi K) (fun k => f (k + 1)) (rng n) := by
  rw [LibDetKernel.sum_split0 K n, h0]; generalize sum (toSemi K) _ (rng n) = S; show K.add K.zero S = S; lib_ring

theorem T3_split (n : Nat) (A B : Nat → Nat → R) :
    T3 K (n + 1) A B = K.add (sum (toSemi K) (fun j => K.mul (K.mul (sg K j) (B 0 j)) (T2 K n (minor A j) (minor B j))) (rng (n + 1)))
      (sum (toSemi K) (fun j => K.mul (K.mul (sg K j) (A 0 j)) (T3 K n (minor A j) (minor B j))) (rng (n + 1))) := by
  unfold T3
  rw [LibDetKernel.sum_split0 K n]
  -- the r = 0 part
  have hr0 : sum (toSemi K) (fun s => sum (toSemi K) (fun u => K.mul (I K 0 s) (K.mul (I K s u) (det K (n + 1) (S3 A 0 s u (B 0) (B s) (B u))))) (rng (n + 1))) (rng (n + 1))
      = sum (toSemi K) (fun j => K.mul (K.mul (sg K j) (B 0 j)) (T2 K n (minor A j) (minor B j))) (rng (n + 1)) := by
    rw [split_drop K n _ (by
      refine Eq.trans (sum_ext (toSemi K) _ (fun _ => K.zero) (fun u => by
        show K.mul (I K 0 0) _ = K.zero; rw [I_zero]; exact DetChain.zero_mul' K _) _) (sum_zero (toSemi K) _))]
    refine Eq.trans (sum_ext (toSemi K) _ (fun s => sum (toSemi K) (fun u => K.mul (I K s u)
        (sum (toSemi K) (fun j => K.mul (K.mul (sg K j) (B 0 j)) (det K n (S2 (minor A j) s u (minor B j s) (minor B j u)))) (rng (n + 1)))) (rng n)) (fun s => by
      rw [split_drop K n _ (by show K.mul (I K 0 (s + 1)) (K.mul (I K (s + 1) 0) _) = K.zero; rw [I_zero]; show K.mul _ (K.mul K.zero _) = K.zero; generalize I K 0 (s + 1) = a; generalize det K (n + 1) _ = d; lib_ring)]
      apply sum_ext (toSemi K); intro u
      rw [I_0s, I_succ]
      show K.mul K.one (K.mul (I K s u) (det K (n + 1) (S3 A 0 (s + 1) (u + 1) (B 0) (B (s + 1)) (B (u + 1))))) = _
      rw [K.one_mul]; rfl) _) ?_
    unfold T2
    refine Eq.trans (sum_ext (toSemi K) _ _ (fun s => sum_ext (toSemi K) _ _ (fun u => mul_sum (toSemi K) _ _ _) _) _) ?_
    refine Eq.trans (sum_ext (toSemi K) _ _ (fun s => sum_swap (toSemi K) _ _ _) _) ?_
    rw [sum_swap (toSemi K)]
    apply sum_ext (toSemi K); intro j
    refine Eq.trans ?_ (mul_sum (toSemi K) _ _ _).symm
    apply sum_ext (toSemi K); intro s
    refine Eq.trans ?_ (mul_sum (toSemi K) _ _ _).symm
    apply sum_ext (toSemi K); intro u
    show K.mul (I K s u) (K.mul (K.mul (sg K j) (B 0 j)) _) = K.mul (K.mul (sg K j) (B 0 j)) (K.mul (indK (toSemi K) (decide (s < u))) _)
    unfold I
    generalize indK (toSemi K) (decide (s < u)) = d; generalize sg K j = g; generalize B 0 j = b
    generalize det K n (S2 (minor A j) s u (minor B j s) (minor B j u)) = q; lib_ring
  have hr1 : sum (toSemi K) (fun r => sum (toSemi K) (fun s => sum (toSemi K) (fun u => K.mul (I K (r + 1) s) (K.mul (I K s u)
        (det K (n + 1) (S3 A (r + 1) s u (B (r + 1)) (B s) (B u))))) (rng (n + 1))) (rng (n + 1))) (rng n)
      = sum (toSemi K) (fun j => K.mul (K.mul (sg K j) (A 0 j)) (sum (toSemi K) (fun r => sum (toSemi K) (fun s => sum (toSemi K) (fun u =>
          K.mul (I K r s) (K.mul (I K s u) (det K n (S3 (minor A j) r s u (minor B j r) (minor B j s) (minor B j u))))) (rng n)) (rng n)) (rng n))) (rng (n + 1)) := by
    refine Eq.trans (sum_ext (toSemi K) _ (fun r => sum (toSemi K) (fun s => sum (toSemi K) (fun u => K.mul (I K r s) (K.mul (I K s u)
        (sum (toSemi K) (fun j => K.mul (K.mul (sg K j) (A 0 j)) (det K n (S3 (minor A j) r s u (minor B j r) (minor B j s) (minor B j u)))) (rng (n + 1))))) (rng n)) (rng n)) (fun r => by
      rw [split_drop K n _ (by
        refine Eq.trans (sum_ext (toSemi K) _ (fun _ => K.zero) (fun u => by
          show K.mul (I K (r + 1) 0) _ = K.zero; rw [I_zero]; exact DetChain.zero_mul' K _) _) (sum_zero (toSemi K) _))]
      apply sum_ext (toSemi K); intro s
      rw [split_drop K n _ (by show K.mul (I K (r + 1) (s + 1)) (K.mul (I K (s + 1) 0) _) = K.zero; rw [I_zero]; generalize I K (r + 1) (s + 1) = a; generalize det K (n + 1) _ = d; show K.mul a (K.mul K.zero d) = K.zero; lib_ring)]
      apply sum_ext (toSemi K); intro u
      rw [I_succ, I_succ]
      rfl) _) ?_
    refine Eq.trans (sum_ext (toSemi K) _ _ (fun r => sum_ext (toSemi K) _ _ (fun s => sum_ext (toSemi K) _ _ (fun u => by
      exact (congrArg (K.mul (I K r s)) (mul_sum (toSemi K) (I K s u) _ _)).trans (mul_sum (toSemi K) (I K r s) _ _)) _) _) _) ?_
    refine Eq.trans (sum_ext (toSemi K) _ _ (fun r => sum_ext (toSemi K) _ _ (fun s => sum_swap (toSemi K) _ _ _) _) _) ?_
    refine Eq.trans (sum_ext (toSemi K) _ _ (fun r => sum_swap (toSemi K) _ _ _) _) ?_
    rw [sum_swap (toSemi K)]
    apply sum_ext (toSemi K); intro j
    refine Eq.trans ?_ (mul_sum (toSemi K) _ _ _).symm
    apply sum_ext (toSemi K); intro r
    refine Eq.trans ?_ (mul_sum (toSemi K) _ _ _).symm
    apply sum_ext (toSemi K); intro s
    refine Eq.trans ?_ (mul_sum (toSemi K) _ _ _).symm
    apply sum_ext (toSemi K); intro u
    show K.mul (I K r s) (K.mul (I K s u) (K.mul (K.mul (sg K j) (A 0 j)) _)) = K.mul (K.mul (sg K j) (A 0 j)) (K.mul (I K r s) (K.mul (I K s u) _))
    generalize I K r s = d1; generalize I K s u = d2; generalize sg K j = g; generalize A 0 j = a
    generalize det K n (S3 (minor A j) r s u (minor B j r) (minor B j s) (minor B j u)) = q; lib_ring
  rw [hr0, hr1]

theorem D3_rows : ∀ (n : Nat) (A B : Nat → Nat → R), D K 3 n A B K.zero = T3 K n A B
  | 0, _, _ => rfl
  | n + 1, A, B => by
    rw [T3_split]
    show sum (toSemi K) (fun j => K.mul (sg K j)
        (K.add (K.mul (B 0 j) (D K 2 n (minor A j) (minor B j) K.zero)) (K.mul (A 0 j) (D K 3 n (minor A j) (minor B j) K.zero)))) (rng (n + 1)) = _
    refine Eq.trans (sum_ext (toSemi K) _ (fun j => K.add (K.mul (K.mul (sg K j) (B 0 j)) (T2 K n (minor A j) (minor B j)))
        (K.mul (K.mul (sg K j) (A 0 j)) (T3 K n (minor A j) (minor B j)))) (fun j => by
      rw [D2_rows, D3_rows n]
      generalize T2 K n (minor A j) (minor B j) = x; generalize T3 K n (minor A j) (minor B j) = y
      generalize sg K j = g; generalize B 0 j = b; generalize A 0 j = a; lib_ring) _) ?_
    exact LibSum.sum_add (toSemi K) _ _ _

end LibD3Rows

#print axioms LibD3Rows.T3_split
#print axioms LibD3Rows.D3_rows

#print axioms LibD3Rows.I_succ
#print axioms LibD3Rows.I_zero
#print axioms LibD3Rows.I_0s
#print axioms LibD3Rows.split_drop
