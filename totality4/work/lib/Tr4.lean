/-
  lib/Tr4.lean — T46 shared library, cycle 645 (G410a): block recursion for tr M⁴.

  Any commutative ring, M (n+1)² = [[a, b], [c, N]], s = b·c, w₁ = bNc, w₂ = bN²c, NN = N·N:
    tr4_succ   tr((MM)(MM)) = a⁴ + 4a²s + 2s² + 4a w₁ + 4w₂ + tr(NN·NN)
  Lean 4 core only, no axioms.
-/
import lib.AdjDual4

namespace LibTr4
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibCharQuad LibNewtonGen3

variable {R : Type} (K : CRing R) (n : Nat) (M : Nat → Nat → R)

def w2 : R := sum (toSemi K) (fun m => K.mul (bN K n M m) (Nc K n M m)) (rng n)

abbrev NN : Nat → Nat → R := mmul (toSemi K) n (sh M) (sh M)

/-- Σ_m b_m (NN·c)_m = w₂. -/
theorem bNNc : sum (toSemi K) (fun m => K.mul (M 0 (m + 1)) (sum (toSemi K) (fun i => K.mul (NN K n M m i) (M (i + 1) 0)) (rng n))) (rng n)
    = w2 K n M := by
  unfold w2 bN Nc
  -- (NN c)_m = Σ_l N_ml (Nc)_l
  have hin : ∀ m, sum (toSemi K) (fun i => K.mul (NN K n M m i) (M (i + 1) 0)) (rng n)
      = sum (toSemi K) (fun l => K.mul (M (m + 1) (l + 1)) (sum (toSemi K) (fun r => K.mul (M (l + 1) (r + 1)) (M (r + 1) 0)) (rng n))) (rng n) := by
    intro m
    show sum (toSemi K) (fun i => K.mul (sum (toSemi K) (fun l => K.mul (M (m + 1) (l + 1)) (M (l + 1) (i + 1))) (rng n)) (M (i + 1) 0)) (rng n) = _
    refine Eq.trans (sum_ext (toSemi K) _ (fun i => sum (toSemi K) (fun l => K.mul (M (m + 1) (l + 1)) (K.mul (M (l + 1) (i + 1)) (M (i + 1) 0))) (rng n)) (fun i => by
      refine Eq.trans (LibSum.sum_mul (toSemi K) _ _ _) ?_
      exact sum_ext (toSemi K) _ _ (fun l => by
        show K.mul (K.mul (M (m + 1) (l + 1)) (M (l + 1) (i + 1))) (M (i + 1) 0) = _
        generalize M (m + 1) (l + 1) = x; generalize M (l + 1) (i + 1) = y; generalize M (i + 1) 0 = z; lib_ring) _) _) ?_
    rw [sum_swap (toSemi K)]
    exact sum_ext (toSemi K) _ _ (fun l => (mul_sum (toSemi K) _ _ _).symm) _
  rw [sum_ext (toSemi K) _ _ (fun m => congrArg (K.mul (M 0 (m + 1))) (hin m))]
  refine Eq.trans (sum_ext (toSemi K) _ (fun m => sum (toSemi K) (fun l => K.mul (K.mul (M 0 (m + 1)) (M (m + 1) (l + 1)))
      (sum (toSemi K) (fun r => K.mul (M (l + 1) (r + 1)) (M (r + 1) 0)) (rng n))) (rng n)) (fun m => by
    refine Eq.trans (mul_sum (toSemi K) _ _ _) ?_
    exact sum_ext (toSemi K) _ _ (fun l => by
      generalize sum (toSemi K) (fun r => K.mul (M (l + 1) (r + 1)) (M (r + 1) 0)) (rng n) = S
      show K.mul (M 0 (m + 1)) (K.mul (M (m + 1) (l + 1)) S) = _
      generalize M 0 (m + 1) = x; generalize M (m + 1) (l + 1) = y; lib_ring) _) _) ?_
  rw [sum_swap (toSemi K)]
  exact sum_ext (toSemi K) _ _ (fun l => (LibSum.sum_mul (toSemi K) _ _ _).symm) _

theorem sum4 (f1 f2 f3 f4 : Nat → R) (l : List Nat) :
    sum (toSemi K) (fun x => K.add (K.add (K.add (f1 x) (f2 x)) (f3 x)) (f4 x)) l
      = K.add (K.add (K.add (sum (toSemi K) f1 l) (sum (toSemi K) f2 l)) (sum (toSemi K) f3 l)) (sum (toSemi K) f4 l) := by
  refine (LibSum.sum_add (toSemi K) _ _ _).trans ?_
  refine congr (congrArg K.add ((LibSum.sum_add (toSemi K) _ _ _).trans (congr (congrArg K.add (LibSum.sum_add (toSemi K) _ _ _)) rfl))) rfl

theorem X1v : sum (toSemi K) (fun m => K.mul (K.add (K.mul (M 0 0) (M 0 (m + 1))) (bN K n M m)) (K.add (K.mul (M (m + 1) 0) (M 0 0)) (Nc K n M m))) (rng n)
    = K.add (K.add (K.mul (K.mul (M 0 0) (M 0 0)) (sbc K n M)) (K.mul (K.add (M 0 0) (M 0 0)) (bNc K n M))) (w2 K n M) := by
  refine Eq.trans (sum_ext (toSemi K) _ (fun m => K.add (K.add (K.add (K.mul (K.mul (M 0 0) (M 0 0)) (K.mul (M 0 (m + 1)) (M (m + 1) 0)))
      (K.mul (M 0 0) (K.mul (M 0 (m + 1)) (Nc K n M m)))) (K.mul (M 0 0) (K.mul (bN K n M m) (M (m + 1) 0)))) (K.mul (bN K n M m) (Nc K n M m))) (fun m => by
    generalize bN K n M m = p; generalize Nc K n M m = q; generalize M 0 0 = a; generalize M 0 (m + 1) = b; generalize M (m + 1) 0 = c; lib_ring) _) ?_
  rw [sum4]
  have a1 : sum (toSemi K) (fun m => K.mul (K.mul (M 0 0) (M 0 0)) (K.mul (M 0 (m + 1)) (M (m + 1) 0))) (rng n) = K.mul (K.mul (M 0 0) (M 0 0)) (sbc K n M) :=
    (mul_sum (toSemi K) _ _ _).symm
  have a2 : sum (toSemi K) (fun m => K.mul (M 0 0) (K.mul (M 0 (m + 1)) (Nc K n M m))) (rng n) = K.mul (M 0 0) (bNc K n M) :=
    (mul_sum (toSemi K) _ _ _).symm
  have a3 : sum (toSemi K) (fun m => K.mul (M 0 0) (K.mul (bN K n M m) (M (m + 1) 0))) (rng n) = K.mul (M 0 0) (bNc K n M) :=
    (mul_sum (toSemi K) _ _ _).symm.trans (congrArg (K.mul (M 0 0)) (swap1 K n M))
  rw [a1, a2, a3]
  show K.add (K.add (K.add (K.mul _ (sbc K n M)) (K.mul _ (bNc K n M))) (K.mul _ (bNc K n M))) (w2 K n M) = _
  generalize sbc K n M = s; generalize bNc K n M = w; generalize w2 K n M = v; generalize M 0 0 = a; lib_ring

theorem X2v : sum (toSemi K) (fun i => K.mul (K.add (K.mul (M (i + 1) 0) (M 0 0)) (Nc K n M i)) (K.add (K.mul (M 0 0) (M 0 (i + 1))) (bN K n M i))) (rng n)
    = K.add (K.add (K.mul (K.mul (M 0 0) (M 0 0)) (sbc K n M)) (K.mul (K.add (M 0 0) (M 0 0)) (bNc K n M))) (w2 K n M) := by
  rw [← X1v]
  exact sum_ext (toSemi K) _ _ (fun i => K.mul_comm _ _) _

theorem X3v : sum (toSemi K) (fun i => sum (toSemi K) (fun m => K.mul (K.add (K.mul (M (i + 1) 0) (M 0 (m + 1))) (NN K n M i m))
      (K.add (K.mul (M (m + 1) 0) (M 0 (i + 1))) (NN K n M m i))) (rng n)) (rng n)
    = K.add (K.add (K.mul (sbc K n M) (sbc K n M)) (K.add (w2 K n M) (w2 K n M)))
        (trace (toSemi K) n (mmul (toSemi K) n (NN K n M) (NN K n M))) := by
  refine Eq.trans (sum_ext (toSemi K) _ (fun i => sum (toSemi K) (fun m => K.add (K.add (K.add
      (K.mul (K.mul (M (i + 1) 0) (M 0 (i + 1))) (K.mul (M 0 (m + 1)) (M (m + 1) 0)))
      (K.mul (M 0 (m + 1)) (K.mul (NN K n M m i) (M (i + 1) 0))))
      (K.mul (M 0 (i + 1)) (K.mul (NN K n M i m) (M (m + 1) 0))))
      (K.mul (NN K n M i m) (NN K n M m i))) (rng n)) (fun i => sum_ext (toSemi K) _ _ (fun m => by
    generalize NN K n M i m = p; generalize NN K n M m i = q; generalize M (i + 1) 0 = ci; generalize M 0 (m + 1) = bm
    generalize M (m + 1) 0 = cm; generalize M 0 (i + 1) = bi; lib_ring) _) _) ?_
  rw [sum_ext (toSemi K) _ _ (fun i => sum4 K _ _ _ _ _), sum4]
  have t1 : sum (toSemi K) (fun i => sum (toSemi K) (fun m => K.mul (K.mul (M (i + 1) 0) (M 0 (i + 1))) (K.mul (M 0 (m + 1)) (M (m + 1) 0))) (rng n)) (rng n)
      = K.mul (sbc K n M) (sbc K n M) := by
    refine (LibSum.sum_mul_sum (toSemi K) (fun i => K.mul (M (i + 1) 0) (M 0 (i + 1))) (fun m => K.mul (M 0 (m + 1)) (M (m + 1) 0)) (rng n) (rng n)).symm.trans ?_
    rw [sbc_comm]; rfl
  have t2 : sum (toSemi K) (fun i => sum (toSemi K) (fun m => K.mul (M 0 (m + 1)) (K.mul (NN K n M m i) (M (i + 1) 0))) (rng n)) (rng n)
      = w2 K n M := by
    rw [sum_swap (toSemi K), ← bNNc]
    exact sum_ext (toSemi K) _ _ (fun m => (mul_sum (toSemi K) _ _ _).symm) _
  have t3 : sum (toSemi K) (fun i => sum (toSemi K) (fun m => K.mul (M 0 (i + 1)) (K.mul (NN K n M i m) (M (m + 1) 0))) (rng n)) (rng n)
      = w2 K n M := by
    rw [← bNNc]
    exact sum_ext (toSemi K) _ _ (fun i => (mul_sum (toSemi K) _ _ _).symm) _
  rw [t1, t2, t3]
  show K.add (K.add (K.add _ _) _) (trace (toSemi K) n (mmul (toSemi K) n (NN K n M) (NN K n M))) = _
  generalize sbc K n M = s; generalize w2 K n M = v
  generalize trace (toSemi K) n (mmul (toSemi K) n (NN K n M) (NN K n M)) = T4
  lib_ring

/-- **tr(P·P) = a⁴ + 4a²s + 2s² + 4a w₁ + 4w₂ + tr(NN·NN)** (P = MM). -/
theorem tr4_succ :
    trace (toSemi K) (n + 1) (mmul (toSemi K) (n + 1) (P K n M) (P K n M))
      = K.add (K.add (K.add (K.add (K.add (K.mul (K.mul (M 0 0) (M 0 0)) (K.mul (M 0 0) (M 0 0)))
          (K.mul (K.add (K.add (K.add K.one K.one) K.one) K.one) (K.mul (K.mul (M 0 0) (M 0 0)) (sbc K n M))))
          (K.mul (K.add K.one K.one) (K.mul (sbc K n M) (sbc K n M))))
          (K.mul (K.add (K.add (K.add K.one K.one) K.one) K.one) (K.mul (M 0 0) (bNc K n M))))
          (K.mul (K.add (K.add (K.add K.one K.one) K.one) K.one) (w2 K n M)))
        (trace (toSemi K) n (mmul (toSemi K) n (NN K n M) (NN K n M))) := by
  show sum (toSemi K) (fun i => sum (toSemi K) (fun m => K.mul (P K n M i m) (P K n M m i)) (rng (n + 1))) (rng (n + 1)) = _
  rw [LibDetKernel.sum_split0 K n, LibDetKernel.sum_split0 K n (fun m => K.mul (P K n M 0 m) (P K n M m 0))]
  have hrow : ∀ i, sum (toSemi K) (fun m => K.mul (P K n M (i + 1) m) (P K n M m (i + 1))) (rng (n + 1))
      = K.add (K.mul (K.add (K.mul (M (i + 1) 0) (M 0 0)) (Nc K n M i)) (K.add (K.mul (M 0 0) (M 0 (i + 1))) (bN K n M i)))
          (sum (toSemi K) (fun m => K.mul (K.add (K.mul (M (i + 1) 0) (M 0 (m + 1))) (NN K n M i m))
            (K.add (K.mul (M (m + 1) 0) (M 0 (i + 1))) (NN K n M m i))) (rng n)) := by
    intro i
    rw [LibDetKernel.sum_split0 K n, pp_i0, pp_0m]
    exact congrArg (K.add _) (sum_ext (toSemi K) _ _ (fun m => by rw [pp_im, pp_im]) _)
  rw [sum_ext (toSemi K) _ _ hrow]
  refine Eq.trans (congrArg (K.add _) (LibSum.sum_add (toSemi K) _ _ _)) ?_
  rw [X2v, X3v, pp_00]
  have h0 : sum (toSemi K) (fun m => K.mul (P K n M 0 (m + 1)) (P K n M (m + 1) 0)) (rng n)
      = sum (toSemi K) (fun m => K.mul (K.add (K.mul (M 0 0) (M 0 (m + 1))) (bN K n M m)) (K.add (K.mul (M (m + 1) 0) (M 0 0)) (Nc K n M m))) (rng n) :=
    sum_ext (toSemi K) _ _ (fun m => by rw [pp_0m, pp_i0]) _
  rw [h0, X1v]
  generalize sbc K n M = s; generalize bNc K n M = w; generalize w2 K n M = v; generalize M 0 0 = a
  generalize trace (toSemi K) n (mmul (toSemi K) n (NN K n M) (NN K n M)) = T4
  show K.add (K.add _ _) (K.add _ _) = _
  lib_ring

end LibTr4

#print axioms LibTr4.bNNc
#print axioms LibTr4.tr4_succ

#print axioms LibTr4.sum4
#print axioms LibTr4.X1v
#print axioms LibTr4.X2v
#print axioms LibTr4.X3v
