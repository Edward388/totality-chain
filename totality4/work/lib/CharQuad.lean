/-
  lib/CharQuad.lean — T46 shared library, cycle 613 (G339b-2 = G339): the x² coefficient of the local factor for general n.

  Any commutative ring, M any n×n, sh M = lower right block of M (i, k ↦ M (i+1) (k+1)):
    e2 n M      e2 0 = 0,  e2 (n+1) M = e2 n (sh M) + M₀₀·tr(sh M) − Σ_{t<n} M₀,ₜ₊₁ Mₜ₊₁,₀     (= sum of principal 2×2 minors)
    quad_coeff  ∃ Q, det(I − xM) = 1 − x·tr M + x²·e2 M + x³·Q                                  (all n)
  (First row expansion: the j = 0 term by induction; for j ≥ 1 the first column is a multiple of x (CharLin.col_div), the remaining minor is constant term + x·… by DetPert,
   and the constant term is [i = t] by IdMinor — so only −M₀,ₜ₊₁Mₜ₊₁,₀ remains in the x² coefficient.)
  Lean 4 core only, no axioms.
-/
import lib.IdMinor

namespace LibCharQuad
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibDetCol LibEulerSum LibCharLin LibDetPert LibIdMinor

variable {R : Type} (K : CRing R)

def sh (M : Nat → Nat → R) : Nat → Nat → R := fun i k => M (i + 1) (k + 1)

def e2 : Nat → (Nat → Nat → R) → R
  | 0, _ => K.zero
  | n + 1, M => K.add (K.add (e2 n (sh M)) (K.mul (M 0 0) (trace (toSemi K) n (sh M))))
      (K.neg (sum (toSemi K) (fun t => K.mul (M 0 (t + 1)) (M (t + 1) 0)) (rng n)))

theorem det_im2 (n' i t : Nat) (hi : i < n' + 1) (ht : t < n' + 1) :
    det K n' (cminor (minor (idM K) (t + 1)) i) = indK (toSemi K) (decide (i = t)) := by
  cases Nat.decEq i t with
  | isTrue h => subst h; rw [det_im2_same, decide_eq_true rfl]; rfl
  | isFalse h => rw [det_im2_diff K n' i t h hi ht, decide_eq_false h]; rfl

/-- DetPert decomposition of the remaining minor (the i-th column minor). -/
theorem cminor_split (n' t i : Nat) (M : Nat → Nat → R) (x : R) :
    det K n' (cminor (minor (imx K M x) (t + 1)) i)
      = K.add (det K n' (cminor (minor (idM K) (t + 1)) i))
          (K.mul x (dq K n' (cminor (minor (idM K) (t + 1)) i) (cminor (minor (fun a b => K.neg (M a b)) (t + 1)) i) x)) := by
  rw [← det_pert]
  exact det_ext K n' _ _ (fun r k _ _ => by
    show K.add (idM K _ _) (K.neg (K.mul x (M _ _))) = K.add (idM K _ _) (K.mul x (K.neg (M _ _)))
    generalize idM K _ _ = I; lib_ring)

/-- Value of the column-expansion coefficient sum: Σ_i sg_i g_i det(…) = sg_t g_t + x·W. -/
def W (n' t : Nat) (M : Nat → Nat → R) (x : R) : R :=
  sum (toSemi K) (fun i => K.mul (K.mul (sg K i) (K.neg (M (i + 1) 0)))
    (dq K n' (cminor (minor (idM K) (t + 1)) i) (cminor (minor (fun a b => K.neg (M a b)) (t + 1)) i) x)) (rng (n' + 1))

theorem colQ_val (n' t : Nat) (ht : t < n' + 1) (M : Nat → Nat → R) (x : R) :
    colQ K n' (minor (imx K M x) (t + 1)) (fun i => K.neg (M (i + 1) 0))
      = K.add (K.mul (sg K t) (K.neg (M (t + 1) 0))) (K.mul x (W K n' t M x)) := by
  show sum (toSemi K) (fun j => K.mul (K.mul (sg K j) (K.neg (M (j + 1) 0))) (det K n' (cminor (minor (imx K M x) (t + 1)) j))) (rng (n' + 1)) = _
  refine Eq.trans (sum_ext_mem (toSemi K) _ (fun j => K.add (K.mul (indK (toSemi K) (decide (j = t))) (K.mul (sg K j) (K.neg (M (j + 1) 0))))
      (K.mul x (K.mul (K.mul (sg K j) (K.neg (M (j + 1) 0)))
        (dq K n' (cminor (minor (idM K) (t + 1)) j) (cminor (minor (fun a b => K.neg (M a b)) (t + 1)) j) x)))) (rng (n' + 1)) (fun j hj => by
      rw [cminor_split, det_im2 K n' j t (LibBinom.mem_rng hj) ht]
      generalize indK (toSemi K) (decide (j = t)) = d
      generalize dq K n' (cminor (minor (idM K) (t + 1)) j) (cminor (minor (fun a b => K.neg (M a b)) (t + 1)) j) x = q
      generalize sg K j = s; generalize M (j + 1) 0 = m
      lib_ring)) ?_
  refine Eq.trans (LibSum.sum_add (toSemi K) _ _ _) ?_
  rw [LibDetKernel.pick_rng K (n' + 1) t ht (fun j => K.mul (sg K j) (K.neg (M (j + 1) 0)))]
  exact congrArg (K.add _) (mul_sum (toSemi K) x _ _).symm

def V (n' : Nat) (M : Nat → Nat → R) (x : R) : R :=
  sum (toSemi K) (fun t => K.mul (K.mul (K.neg (sg K (t + 1))) (M 0 (t + 1))) (W K n' t M x)) (rng (n' + 1))

theorem rest_term (n' t : Nat) (ht : t < n' + 1) (M : Nat → Nat → R) (x : R) :
    K.mul (K.mul (sg K (t + 1)) (imx K M x 0 (t + 1))) (det K (n' + 1) (minor (imx K M x) (t + 1)))
      = K.add (K.mul (K.mul x x) (K.neg (K.mul (M 0 (t + 1)) (M (t + 1) 0))))
          (K.mul (K.mul (K.mul x x) x) (K.mul (K.mul (K.neg (sg K (t + 1))) (M 0 (t + 1))) (W K n' t M x))) := by
  rw [col_div K n' (minor (imx K M x) (t + 1)) x (fun i => K.neg (M (i + 1) 0)) (fun i _ => by
      show K.add (idM K (i + 1) 0) (K.neg (K.mul x (M (i + 1) 0))) = K.mul x (K.neg (M (i + 1) 0))
      rw [idM_succ_zero]; lib_ring), colQ_val K n' t ht M x]
  show K.mul (K.mul (K.mul (sg K t) (K.neg K.one)) (K.add (idM K 0 (t + 1)) (K.neg (K.mul x (M 0 (t + 1)))))) _ = _
  rw [idM_zero_succ]
  have hs := LibCompanionChar.sg_sq K t
  show _ = K.add _ (K.mul _ (K.mul (K.mul (K.neg (K.mul (sg K t) (K.neg K.one))) (M 0 (t + 1))) _))
  generalize W K n' t M x = w at *
  generalize M 0 (t + 1) = m; generalize M (t + 1) 0 = m'
  generalize sg K t = s at hs ⊢
  have e : K.mul (K.mul (K.mul s (K.neg K.one)) (K.add K.zero (K.neg (K.mul x m)))) (K.mul x (K.add (K.mul s (K.neg m')) (K.mul x w)))
      = K.add (K.mul (K.mul x x) (K.mul (K.mul s s) (K.neg (K.mul m m')))) (K.mul (K.mul (K.mul x x) x) (K.mul (K.mul (K.neg (K.mul s (K.neg K.one))) m) w)) := by
    lib_ring
  rw [e, hs]
  generalize K.mul (K.mul (K.mul x x) x) (K.mul (K.mul (K.neg (K.mul s (K.neg K.one))) m) w) = z
  lib_ring

theorem rest_sum (n' : Nat) (M : Nat → Nat → R) (x : R) :
    sum (toSemi K) (fun t => K.mul (K.mul (sg K (t + 1)) (imx K M x 0 (t + 1))) (det K (n' + 1) (minor (imx K M x) (t + 1)))) (rng (n' + 1))
      = K.add (K.mul (K.mul x x) (K.neg (sum (toSemi K) (fun t => K.mul (M 0 (t + 1)) (M (t + 1) 0)) (rng (n' + 1)))))
          (K.mul (K.mul (K.mul x x) x) (V K n' M x)) := by
  refine Eq.trans (sum_ext_mem (toSemi K) _ _ (rng (n' + 1)) (fun t ht => rest_term K n' t (LibBinom.mem_rng ht) M x)) ?_
  refine Eq.trans (LibSum.sum_add (toSemi K) _ _ _) ?_
  rw [← LibSum.sum_neg K (fun t => K.mul (M 0 (t + 1)) (M (t + 1) 0))]
  refine Eq.trans (congrArg (fun z => K.add z _) (mul_sum (toSemi K) (K.mul x x) _ _).symm) ?_
  exact congrArg (K.add _) (mul_sum (toSemi K) (K.mul (K.mul x x) x) _ _).symm

/-- **∃ Q, det(I − xM) = 1 − x tr M + x² e2 M + x³ Q** (all n). -/
theorem quad_coeff (x : R) : ∀ (n : Nat) (M : Nat → Nat → R), ∃ Q,
    det K n (imx K M x) = K.add (K.add (K.add K.one (K.neg (K.mul x (trace (toSemi K) n M)))) (K.mul (K.mul x x) (e2 K n M)))
      (K.mul (K.mul (K.mul x x) x) Q)
  | 0, M => ⟨K.zero, by
      show K.one = K.add (K.add (K.add K.one (K.neg (K.mul x K.zero))) (K.mul (K.mul x x) K.zero)) (K.mul (K.mul (K.mul x x) x) K.zero)
      lib_ring⟩
  | 1, M => by
      refine ⟨K.zero, ?_⟩
      rw [LibDet.det_one]
      show K.add (indK (toSemi K) (decide ((0 : Nat) = 0))) (K.neg (K.mul x (M 0 0)))
        = K.add (K.add (K.add K.one (K.neg (K.mul x (K.add (M 0 0) K.zero)))) (K.mul (K.mul x x)
            (K.add (K.add K.zero (K.mul (M 0 0) K.zero)) (K.neg K.zero)))) (K.mul (K.mul (K.mul x x) x) K.zero)
      rw [decide_eq_true rfl]
      show K.add K.one _ = _
      lib_ring
  | n' + 2, M => by
      obtain ⟨Q0, hQ0⟩ := quad_coeff x (n' + 1) (sh M)
      have e0 : det K (n' + 1 + 1) (imx K M x)
          = K.add (K.mul (K.mul (sg K 0) (imx K M x 0 0)) (det K (n' + 1) (minor (imx K M x) 0)))
              (sum (toSemi K) (fun t => K.mul (K.mul (sg K (t + 1)) (imx K M x 0 (t + 1))) (det K (n' + 1) (minor (imx K M x) (t + 1)))) (rng (n' + 1))) :=
        LibDetKernel.sum_split0 K (n' + 1) _
      have em : det K (n' + 1) (minor (imx K M x) 0) = det K (n' + 1) (imx K (sh M) x) :=
        det_ext K (n' + 1) _ _ (fun i k _ _ => by
          show K.add (idM K (i + 1) (k + 1)) (K.neg (K.mul x (M (i + 1) (k + 1)))) = _
          rw [idM_succ]; rfl)
      have etr : trace (toSemi K) (n' + 1 + 1) M = K.add (M 0 0) (trace (toSemi K) (n' + 1) (sh M)) :=
        LibDetKernel.sum_split0 K (n' + 1) _
      refine ⟨K.add (K.add Q0 (K.neg (K.mul (M 0 0) (e2 K (n' + 1) (sh M))))) (K.add (K.neg (K.mul x (K.mul (M 0 0) Q0))) (V K n' M x)), ?_⟩
      rw [e0, em, hQ0, rest_sum, etr]
      show K.add (K.mul (K.mul K.one (K.add (idM K 0 0) (K.neg (K.mul x (M 0 0))))) _) _
        = K.add (K.add (K.add K.one _) (K.mul (K.mul x x) (K.add (K.add (e2 K (n' + 1) (sh M)) (K.mul (M 0 0) (trace (toSemi K) (n' + 1) (sh M))))
            (K.neg (sum (toSemi K) (fun t => K.mul (M 0 (t + 1)) (M (t + 1) 0)) (rng (n' + 1))))))) _
      rw [show idM K 0 0 = K.one by show indK (toSemi K) (decide ((0 : Nat) = 0)) = K.one; rw [decide_eq_true rfl]; rfl]
      generalize e2 K (n' + 1) (sh M) = E
      generalize trace (toSemi K) (n' + 1) (sh M) = T
      generalize sum (toSemi K) (fun t => K.mul (M 0 (t + 1)) (M (t + 1) 0)) (rng (n' + 1)) = S
      generalize V K n' M x = v
      generalize M 0 0 = m
      lib_ring

end LibCharQuad

#print axioms LibCharQuad.det_im2
#print axioms LibCharQuad.cminor_split
#print axioms LibCharQuad.colQ_val
#print axioms LibCharQuad.rest_sum
#print axioms LibCharQuad.quad_coeff

#print axioms LibCharQuad.rest_term
