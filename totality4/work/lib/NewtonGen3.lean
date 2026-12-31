/-
  lib/NewtonGen3.lean — T46 shared library, cycle 616 (G360): Newton k = 3 for general n.

  Any commutative ring, M (n+1)×(n+1) = [[a, b], [c, N]] (N = sh M):
    pp_00 … pp_im   block entries of (MM)
    tr3_succ        tr(MM·M) = a³ + 3a(b·c) + 3 bNc + tr(NN·N)
    newton3         tr(M³) = c₁³ − 3c₁e₂ + 3e₃          (all n; e₂ = CharQuad.e2, e₃ = E3Rec.e3)
    newton3_c       the same with CharPolyC.c: tr M³ = c₁³ − 3c₁c₂ + 3c₃
  Lean 4 core only, no axioms.
-/
import lib.E3Rec

namespace LibNewtonGen3
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibCharQuad LibE3Rec

variable {R : Type} (K : CRing R) (n : Nat) (M : Nat → Nat → R)

def bv (t : Nat) : R := M 0 (t + 1)
def cv (t : Nat) : R := M (t + 1) 0
def bN (m : Nat) : R := sum (toSemi K) (fun t => K.mul (M 0 (t + 1)) (M (t + 1) (m + 1))) (rng n)
def Nc (i : Nat) : R := sum (toSemi K) (fun r => K.mul (M (i + 1) (r + 1)) (M (r + 1) 0)) (rng n)
def sbc : R := sum (toSemi K) (fun t => K.mul (M 0 (t + 1)) (M (t + 1) 0)) (rng n)
def bNc : R := sum (toSemi K) (fun t => K.mul (M 0 (t + 1)) (Nc K n M t)) (rng n)

abbrev P : Nat → Nat → R := mmul (toSemi K) (n + 1) M M

theorem pp_00 : P K n M 0 0 = K.add (K.mul (M 0 0) (M 0 0)) (sbc K n M) :=
  LibDetKernel.sum_split0 K n _
theorem pp_0m (m : Nat) : P K n M 0 (m + 1) = K.add (K.mul (M 0 0) (M 0 (m + 1))) (bN K n M m) :=
  LibDetKernel.sum_split0 K n _
theorem pp_i0 (i : Nat) : P K n M (i + 1) 0 = K.add (K.mul (M (i + 1) 0) (M 0 0)) (Nc K n M i) :=
  LibDetKernel.sum_split0 K n _
theorem pp_im (i m : Nat) : P K n M (i + 1) (m + 1)
    = K.add (K.mul (M (i + 1) 0) (M 0 (m + 1))) (mmul (toSemi K) n (sh M) (sh M) i m) :=
  LibDetKernel.sum_split0 K n _

theorem swap1 : sum (toSemi K) (fun m => K.mul (bN K n M m) (M (m + 1) 0)) (rng n) = bNc K n M := by
  unfold bN bNc Nc
  refine Eq.trans (sum_ext (toSemi K) _ (fun m => sum (toSemi K) (fun t => K.mul (M 0 (t + 1)) (K.mul (M (t + 1) (m + 1)) (M (m + 1) 0))) (rng n)) (fun m => by
    rw [show K.mul (sum (toSemi K) (fun t => K.mul (M 0 (t + 1)) (M (t + 1) (m + 1))) (rng n)) (M (m + 1) 0)
        = K.mul (M (m + 1) 0) (sum (toSemi K) (fun t => K.mul (M 0 (t + 1)) (M (t + 1) (m + 1))) (rng n)) from K.mul_comm _ _]
    refine Eq.trans (mul_sum (toSemi K) _ _ _) ?_
    exact sum_ext (toSemi K) _ _ (fun t => by
      show K.mul (M (m + 1) 0) (K.mul (M 0 (t + 1)) (M (t + 1) (m + 1))) = _
      generalize M (m + 1) 0 = x; generalize M 0 (t + 1) = y; generalize M (t + 1) (m + 1) = z; lib_ring) _) _) ?_
  rw [sum_swap (toSemi K)]
  exact sum_ext (toSemi K) _ _ (fun t => (mul_sum (toSemi K) _ _ _).symm) _

theorem swap2 : sum (toSemi K) (fun i => K.mul (Nc K n M i) (M 0 (i + 1))) (rng n) = bNc K n M :=
  sum_ext (toSemi K) _ _ (fun i => K.mul_comm _ _) _

theorem swap3 : sum (toSemi K) (fun i => sum (toSemi K) (fun m => K.mul (K.mul (M (i + 1) 0) (M 0 (m + 1))) (M (m + 1) (i + 1))) (rng n)) (rng n)
    = bNc K n M := by
  rw [sum_swap (toSemi K)]
  unfold bNc Nc
  apply sum_ext (toSemi K); intro m
  refine Eq.trans ?_ (mul_sum (toSemi K) _ _ _).symm
  exact sum_ext (toSemi K) _ _ (fun i => by
    show K.mul (K.mul (M (i + 1) 0) (M 0 (m + 1))) (M (m + 1) (i + 1)) = K.mul (M 0 (m + 1)) (K.mul (M (m + 1) (i + 1)) (M (i + 1) 0))
    generalize M (i + 1) 0 = x; generalize M 0 (m + 1) = y; generalize M (m + 1) (i + 1) = z; lib_ring) _

theorem sbc_comm : sum (toSemi K) (fun i => K.mul (M (i + 1) 0) (M 0 (i + 1))) (rng n) = sbc K n M :=
  sum_ext (toSemi K) _ _ (fun i => K.mul_comm _ _) _

/-- **tr(MM·M) = a³ + 3a(b·c) + 3bNc + tr(NN·N).** -/
theorem tr3_succ :
    trace (toSemi K) (n + 1) (mmul (toSemi K) (n + 1) (P K n M) M)
      = K.add (K.add (K.add (K.mul (K.mul (M 0 0) (M 0 0)) (M 0 0)) (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (M 0 0) (sbc K n M))))
          (K.mul (K.add (K.add K.one K.one) K.one) (bNc K n M)))
        (trace (toSemi K) n (mmul (toSemi K) n (mmul (toSemi K) n (sh M) (sh M)) (sh M))) := by
  show sum (toSemi K) (fun i => sum (toSemi K) (fun m => K.mul (P K n M i m) (M m i)) (rng (n + 1))) (rng (n + 1)) = _
  rw [LibDetKernel.sum_split0 K n, LibDetKernel.sum_split0 K n (fun m => K.mul (P K n M 0 m) (M m 0))]
  have hrow : ∀ i, sum (toSemi K) (fun m => K.mul (P K n M (i + 1) m) (M m (i + 1))) (rng (n + 1))
      = K.add (K.add (K.mul (K.mul (M (i + 1) 0) (M 0 0)) (M 0 (i + 1))) (K.mul (Nc K n M i) (M 0 (i + 1))))
          (K.add (sum (toSemi K) (fun m => K.mul (K.mul (M (i + 1) 0) (M 0 (m + 1))) (M (m + 1) (i + 1))) (rng n))
            (mmul (toSemi K) n (mmul (toSemi K) n (sh M) (sh M)) (sh M) i i)) := by
    intro i
    rw [LibDetKernel.sum_split0 K n, pp_i0]
    have e2 : sum (toSemi K) (fun m => K.mul (P K n M (i + 1) (m + 1)) (M (m + 1) (i + 1))) (rng n)
        = K.add (sum (toSemi K) (fun m => K.mul (K.mul (M (i + 1) 0) (M 0 (m + 1))) (M (m + 1) (i + 1))) (rng n))
            (mmul (toSemi K) n (mmul (toSemi K) n (sh M) (sh M)) (sh M) i i) := by
      refine Eq.trans (sum_ext (toSemi K) _ (fun m => K.add (K.mul (K.mul (M (i + 1) 0) (M 0 (m + 1))) (M (m + 1) (i + 1)))
          (K.mul (mmul (toSemi K) n (sh M) (sh M) i m) (sh M m i))) (fun m => by
        rw [pp_im]
        show K.mul (K.add (K.mul (M (i + 1) 0) (M 0 (m + 1))) (mmul (toSemi K) n (sh M) (sh M) i m)) (M (m + 1) (i + 1)) = _
        generalize mmul (toSemi K) n (sh M) (sh M) i m = q; generalize M (i + 1) 0 = x; generalize M 0 (m + 1) = y
        show _ = K.add _ (K.mul q (M (m + 1) (i + 1)))
        generalize M (m + 1) (i + 1) = z; lib_ring) _) ?_
      exact LibSum.sum_add (toSemi K) _ _ _
    rw [e2]
    generalize sum (toSemi K) (fun m => K.mul (K.mul (M (i + 1) 0) (M 0 (m + 1))) (M (m + 1) (i + 1))) (rng n) = S
    generalize mmul (toSemi K) n (mmul (toSemi K) n (sh M) (sh M)) (sh M) i i = T
    generalize Nc K n M i = q; generalize M (i + 1) 0 = x; generalize M 0 0 = y; generalize M 0 (i + 1) = z
    lib_ring
  rw [sum_ext (toSemi K) _ _ hrow]
  have hsum : sum (toSemi K) (fun i => K.add (K.add (K.mul (K.mul (M (i + 1) 0) (M 0 0)) (M 0 (i + 1))) (K.mul (Nc K n M i) (M 0 (i + 1))))
          (K.add (sum (toSemi K) (fun m => K.mul (K.mul (M (i + 1) 0) (M 0 (m + 1))) (M (m + 1) (i + 1))) (rng n))
            (mmul (toSemi K) n (mmul (toSemi K) n (sh M) (sh M)) (sh M) i i))) (rng n)
      = K.add (K.add (K.mul (M 0 0) (sbc K n M)) (bNc K n M))
          (K.add (bNc K n M) (trace (toSemi K) n (mmul (toSemi K) n (mmul (toSemi K) n (sh M) (sh M)) (sh M)))) := by
    refine (LibSum.sum_add (toSemi K) _ _ _).trans ?_
    refine congr (congrArg K.add ((LibSum.sum_add (toSemi K) _ _ _).trans (congr (congrArg K.add ?_) (swap2 K n M))))
      ((LibSum.sum_add (toSemi K) _ _ _).trans (congr (congrArg K.add (swap3 K n M)) rfl))
    rw [← sbc_comm]
    refine Eq.trans ?_ (mul_sum (toSemi K) _ _ _).symm
    exact sum_ext (toSemi K) _ _ (fun i => by
      show K.mul (K.mul (M (i + 1) 0) (M 0 0)) (M 0 (i + 1)) = K.mul (M 0 0) (K.mul (M (i + 1) 0) (M 0 (i + 1)))
      generalize M (i + 1) 0 = x; generalize M 0 0 = y; generalize M 0 (i + 1) = z; lib_ring) _
  rw [hsum]
  have h2 : sum (toSemi K) (fun m => K.mul (P K n M 0 (m + 1)) (M (m + 1) 0)) (rng n) = K.add (K.mul (M 0 0) (sbc K n M)) (bNc K n M) := by
    refine Eq.trans (sum_ext (toSemi K) _ (fun m => K.add (K.mul (M 0 0) (K.mul (M 0 (m + 1)) (M (m + 1) 0))) (K.mul (bN K n M m) (M (m + 1) 0))) (fun m => by
      rw [pp_0m]; generalize bN K n M m = q; generalize M 0 0 = x; generalize M 0 (m + 1) = y; generalize M (m + 1) 0 = z; lib_ring) _) ?_
    refine (LibSum.sum_add (toSemi K) _ _ _).trans (congr (congrArg K.add (mul_sum (toSemi K) _ _ _).symm) (swap1 K n M))
  rw [h2, pp_00]
  generalize sbc K n M = s; generalize bNc K n M = w; generalize M 0 0 = a
  generalize trace (toSemi K) n (mmul (toSemi K) n (mmul (toSemi K) n (sh M) (sh M)) (sh M)) = T3
  lib_ring

theorem ey : sum (toSemi K) (fun t => K.mul (M 0 (t + 1))
      (K.add (K.mul (M (t + 1) 0) (trace (toSemi K) n (sh M))) (K.neg (Nc K n M t)))) (rng n)
    = K.add (K.mul (sbc K n M) (trace (toSemi K) n (sh M))) (K.neg (bNc K n M)) := by
  refine Eq.trans (sum_ext (toSemi K) _ (fun t => K.add (K.mul (trace (toSemi K) n (sh M)) (K.mul (M 0 (t + 1)) (M (t + 1) 0)))
      (K.neg (K.mul (M 0 (t + 1)) (Nc K n M t)))) (fun t => by
    generalize trace (toSemi K) n (sh M) = T; generalize Nc K n M t = q; generalize M 0 (t + 1) = b; generalize M (t + 1) 0 = c
    lib_ring) _) ?_
  refine (LibSum.sum_add (toSemi K) _ _ _).trans ?_
  rw [LibSum.sum_neg K]
  refine congr (congrArg K.add ((mul_sum (toSemi K) _ _ _).symm.trans (K.mul_comm _ _))) rfl

/-- **tr(M³) = c₁³ − 3c₁e₂ + 3e₃** (all n). -/
theorem newton3 : ∀ (n : Nat) (M : Nat → Nat → R),
    trace (toSemi K) n (mmul (toSemi K) n (mmul (toSemi K) n M M) M)
      = K.add (K.add (K.mul (K.mul (trace (toSemi K) n M) (trace (toSemi K) n M)) (trace (toSemi K) n M))
          (K.neg (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (trace (toSemi K) n M) (e2 K n M)))))
          (K.mul (K.add (K.add K.one K.one) K.one) (e3 K n M))
  | 0, _ => by
    show K.zero = K.add (K.add (K.mul (K.mul K.zero K.zero) K.zero) (K.neg (K.mul (K.add (K.add K.one K.one) K.one) (K.mul K.zero K.zero))))
      (K.mul (K.add (K.add K.one K.one) K.one) K.zero)
    lib_ring
  | n + 1, M => by
    rw [tr3_succ, newton3 n (sh M)]
    have etr : trace (toSemi K) (n + 1) M = K.add (M 0 0) (trace (toSemi K) n (sh M)) := LibDetKernel.sum_split0 K n _
    rw [etr]
    show _ = K.add _ (K.mul _ (K.add (K.add (e3 K n (sh M)) (K.mul (M 0 0) (e2 K n (sh M))))
      (K.neg (sum (toSemi K) (fun t => K.mul (M 0 (t + 1))
        (K.add (K.mul (M (t + 1) 0) (trace (toSemi K) n (sh M))) (K.neg (Nc K n M t)))) (rng n)))))
    rw [ey]
    show _ = K.add (K.add _ (K.neg (K.mul _ (K.mul _ (K.add (K.add (e2 K n (sh M)) (K.mul (M 0 0) (trace (toSemi K) n (sh M)))) (K.neg (sbc K n M))))))) _
    generalize e3 K n (sh M) = E3; generalize e2 K n (sh M) = E2; generalize trace (toSemi K) n (sh M) = T
    generalize sbc K n M = s; generalize bNc K n M = w; generalize M 0 0 = a
    lib_ring

/-- **tr M³ = c₁³ − 3c₁c₂ + 3c₃** (CharPolyC.c, all n). -/
theorem newton3_c (n : Nat) (M : Nat → Nat → R) :
    trace (toSemi K) n (mmul (toSemi K) n (mmul (toSemi K) n M M) M)
      = K.add (K.add (K.mul (K.mul (LibCharPolyC.c K 1 n M) (LibCharPolyC.c K 1 n M)) (LibCharPolyC.c K 1 n M))
          (K.neg (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (LibCharPolyC.c K 1 n M) (LibCharPolyC.c K 2 n M)))))
          (K.mul (K.add (K.add K.one K.one) K.one) (LibCharPolyC.c K 3 n M)) := by
  rw [LibCharPolyC.c1, LibCharPolyC.c2, c3_e3]; exact newton3 K n M

end LibNewtonGen3

#print axioms LibNewtonGen3.tr3_succ
#print axioms LibNewtonGen3.newton3
#print axioms LibNewtonGen3.newton3_c

#print axioms LibNewtonGen3.pp_00
#print axioms LibNewtonGen3.pp_0m
#print axioms LibNewtonGen3.pp_i0
#print axioms LibNewtonGen3.pp_im
#print axioms LibNewtonGen3.swap1
#print axioms LibNewtonGen3.swap2
#print axioms LibNewtonGen3.swap3
#print axioms LibNewtonGen3.sbc_comm
#print axioms LibNewtonGen3.ey
