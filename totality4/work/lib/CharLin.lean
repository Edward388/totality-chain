/-
  lib/CharLin.lean — T46 shared library, cycle 594 (G318): linear coefficient of the local factor for general n.

  Any commutative ring, M any n×n:
    colQ / col_div   if the first column is c·g then det = c · colQ (column expansion, DetCol)
    lin_coeff        ∃ Q, det(I − xM) = 1 − x·tr M + x²·Q        (every n; x-coefficient of the local factor = −tr M)
  (first-row expansion: the j = 0 term by induction; for j ≥ 1 the minor's first column is a multiple of x, so divisible by x².)
  Lean 4 core only, no axioms.
-/
import lib.Sym2ThreeDet

namespace LibCharLin
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibDetCol LibEulerSum

variable {R : Type} (K : CRing R)

def colQ (n : Nat) (B : Nat → Nat → R) (g : Nat → R) : R :=
  sum (toSemi K) (fun j => K.mul (K.mul (sg K j) (g j)) (det K n (cminor B j))) (rng (n + 1))

def restQ : Nat → (Nat → Nat → R) → (Nat → R) → R
  | 0, _, _ => K.zero
  | n' + 1, B, g => colQ K n' B g

theorem col_div (n : Nat) (B : Nat → Nat → R) (c : R) (g : Nat → R) (h : ∀ i, i < n + 1 → B i 0 = K.mul c (g i)) :
    det K (n + 1) B = K.mul c (colQ K n B g) := by
  rw [det_col_expand]
  refine Eq.trans ?_ (mul_sum (toSemi K) c _ _).symm
  exact sum_ext_mem (toSemi K) _ _ (rng (n + 1)) (fun j hj => by
    rw [h j (LibBinom.mem_rng hj)]
    show K.mul (K.mul (sg K j) (K.mul c (g j))) (det K n (cminor B j)) = K.mul c (K.mul (K.mul (sg K j) (g j)) (det K n (cminor B j)))
    generalize sg K j = s; generalize det K n (cminor B j) = D; lib_ring)

theorem idM_succ (i k : Nat) : idM K (i + 1) (k + 1) = idM K i k := by
  show indK (toSemi K) (decide (i + 1 = k + 1)) = indK (toSemi K) (decide (i = k))
  rw [LibGS.decide_congr (p := i + 1 = k + 1) (q := i = k) Nat.succ.inj (fun h => by rw [h])]

theorem idM_succ_zero (i : Nat) : idM K (i + 1) 0 = K.zero := by
  show indK (toSemi K) (decide (i + 1 = 0)) = K.zero
  rw [decide_eq_false (fun h => Nat.noConfusion h)]; rfl

theorem idM_zero_succ (k : Nat) : idM K 0 (k + 1) = K.zero := by
  show indK (toSemi K) (decide (0 = k + 1)) = K.zero
  rw [decide_eq_false (fun h => Nat.noConfusion h)]; rfl

/-- **∃ Q, det(I − xM) = 1 − x tr M + x² Q.** -/
theorem lin_coeff (x : R) : ∀ (n : Nat) (M : Nat → Nat → R), ∃ Q,
    det K n (imx K M x) = K.add (K.add K.one (K.neg (K.mul x (trace (toSemi K) n M)))) (K.mul (K.mul x x) Q)
  | 0, M => ⟨K.zero, by show K.one = K.add (K.add K.one (K.neg (K.mul x K.zero))) (K.mul (K.mul x x) K.zero); lib_ring⟩
  | n + 1, M => by
    obtain ⟨Q0, hQ0⟩ := lin_coeff x n (fun i k => M (i + 1) (k + 1))
    -- first-row expansion
    have e0 : det K (n + 1) (imx K M x)
        = K.add (K.mul (K.mul (sg K 0) (imx K M x 0 0)) (det K n (minor (imx K M x) 0)))
            (sum (toSemi K) (fun t => K.mul (K.mul (sg K (t + 1)) (imx K M x 0 (t + 1))) (det K n (minor (imx K M x) (t + 1)))) (rng n)) :=
      LibDetKernel.sum_split0 K n _
    have em : det K n (minor (imx K M x) 0) = det K n (imx K (fun i k => M (i + 1) (k + 1)) x) :=
      det_ext K n _ _ (fun i k _ _ => by
        show K.add (idM K (i + 1) (k + 1)) (K.neg (K.mul x (M (i + 1) (k + 1)))) = _
        rw [idM_succ]; rfl)
    -- j ≥ 1 term: the minor's first column is −x·M (i+1) 0
    have er : ∀ t, t < n → det K n (minor (imx K M x) (t + 1))
        = K.mul x (restQ K n (minor (imx K M x) (t + 1)) (fun i => K.neg (M (i + 1) 0))) := by
      intro t ht
      cases n with
      | zero => exact absurd ht (Nat.not_lt_zero _)
      | succ n' =>
        exact col_div K n' _ x _ (fun i _ => by
          show K.add (idM K (i + 1) 0) (K.neg (K.mul x (M (i + 1) 0))) = K.mul x (K.neg (M (i + 1) 0))
          rw [idM_succ_zero]; lib_ring)
    let G : Nat → R := fun t => K.mul (K.mul (sg K (t + 1)) (K.neg (M 0 (t + 1))))
      (restQ K n (minor (imx K M x) (t + 1)) (fun i => K.neg (M (i + 1) 0)))
    have esum : sum (toSemi K) (fun t => K.mul (K.mul (sg K (t + 1)) (imx K M x 0 (t + 1))) (det K n (minor (imx K M x) (t + 1)))) (rng n)
        = K.mul (K.mul x x) (sum (toSemi K) G (rng n)) := by
      refine Eq.trans ?_ (mul_sum (toSemi K) _ _ _).symm
      exact sum_ext_mem (toSemi K) _ _ (rng n) (fun t ht => by
        rw [er t (LibBinom.mem_rng ht)]
        show K.mul (K.mul (sg K (t + 1)) (K.add (idM K 0 (t + 1)) (K.neg (K.mul x (M 0 (t + 1)))))) (K.mul x _)
          = K.mul (K.mul x x) (K.mul (K.mul (sg K (t + 1)) (K.neg (M 0 (t + 1)))) _)
        rw [idM_zero_succ]
        generalize sg K (t + 1) = s; generalize M 0 (t + 1) = m
        generalize (restQ K n (minor (imx K M x) (t + 1)) (fun i => K.neg (M (i + 1) 0))) = q
        lib_ring)
    have etr : trace (toSemi K) (n + 1) M = K.add (M 0 0) (trace (toSemi K) n (fun i k => M (i + 1) (k + 1))) :=
      LibDetKernel.sum_split0 K n _
    refine ⟨K.add (K.add (K.mul (M 0 0) (trace (toSemi K) n (fun i k => M (i + 1) (k + 1)))) (K.add Q0 (K.neg (K.mul x (K.mul (M 0 0) Q0)))))
      (sum (toSemi K) G (rng n)), ?_⟩
    rw [e0, em, hQ0, esum, etr]
    show K.add (K.mul (K.mul K.one (K.add K.one (K.neg (K.mul x (M 0 0))))) _) _ = _
    generalize trace (toSemi K) n (fun i k => M (i + 1) (k + 1)) = T
    generalize sum (toSemi K) G (rng n) = S
    generalize M 0 0 = m
    lib_ring

end LibCharLin

#print axioms LibCharLin.col_div
#print axioms LibCharLin.lin_coeff

#print axioms LibCharLin.idM_succ
#print axioms LibCharLin.idM_succ_zero
#print axioms LibCharLin.idM_zero_succ
