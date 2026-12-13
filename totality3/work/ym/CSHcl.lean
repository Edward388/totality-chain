/-
  ym/CSHcl — T45C-g5 step 6d(ii): the clustering hypothesis `hcl` of the gap step (CSErr.gap_err, CSCenD.gap_cen)
  from the clustering bound of the centred correlation (PlaqClus.gam_bound), as rational algebra.  If
      2Γ ≤ p_z ((B_c u^{2ᵏ} + ε) p_z²),   0 ≤ p_z ≤ Z_m,   0 ≤ u ≤ r²,   Z_m³ ε ≤ E,   M ≥ 1,
  then
      Γ + 2E ≤ (Z_m³ B_c) r^{2^{k+1}} + δ,     δ = 4EM + 4E²  (CSGapN.dE).
  The clustering distance R = 2ᵏ (= ee k + 1) of the plaquette pair at the end of the chain gives u^R ≤ r^{2R}.
    pw_sq        (r²)ⁿ = r^{2n}
    le_of_double g + g ≤ X, X ≥ 0 ⇒ g ≤ X
    hcl_alg      the bound above
    gam_abs      abs(z), abs(c), abs(m), abs(m′) ≤ Z_m ⇒ abs(Γ) ≤ Z_m (Z_m Z_m + Z_m Z_m)
  Lean 4 core only, no axioms.
-/
import ym.CSGapN
import ym.CSCen

namespace CSHcl

open LibRat LibRing Open.YangMillsC.RatORing LinkIntegral CSGap

theorem pw_sq (r : Q) : ∀ n, pwR ratR (ratR.mul r r) n = pwR ratR r (n + n)
  | 0 => rfl
  | n + 1 => by
    rw [show n + 1 + (n + 1) = n + n + 1 + 1 by lib_nat]
    show ratR.mul (pwR ratR (ratR.mul r r) n) (ratR.mul r r) = ratR.mul (ratR.mul (pwR ratR r (n + n)) r) r
    rw [pw_sq r n]
    generalize pwR ratR r (n + n) = p
    lib_ring

theorem le_of_double (g X : Q) (hX : ratO.le ratR.zero X) (h : ratO.le (ratR.add g g) X) : ratO.le g X := by
  cases ratO.le_total ratR.zero g with
  | inl hg =>
    exact ratO.le_trans _ _ _ (RatioGap.le_of_sub ratR ratO _ _ (TMZ.nn_eq ratR ratO _ _ (by lib_ring) hg)) h
  | inr hg => exact ratO.le_trans _ _ _ hg hX

/-- **the clustering hypothesis of the gap step** -/
theorem hcl_alg (g E M pz Zm Bc u r ε : Q) (k : Nat)
    (hpz : ratO.le ratR.zero pz) (hZm : ratO.le pz Zm) (hBc : ratO.le ratR.zero Bc) (hu : ratO.le ratR.zero u)
    (hur : ratO.le u (ratR.mul r r)) (hε : ratO.le ratR.zero ε) (hE : ratO.le ratR.zero E) (hM : ratO.le ratR.one M)
    (hεE : ratO.le (ratR.mul (ratR.mul (ratR.mul Zm Zm) Zm) ε) E)
    (hg : ratO.le (ratR.add g g)
      (ratR.mul pz (ratR.mul (ratR.add (ratR.mul Bc (pwR ratR u (ee k + 1))) ε) (ratR.mul pz pz)))) :
    ratO.le (ratR.add g (ratR.add E E))
      (ratR.add (ratR.mul (ratR.mul (ratR.mul (ratR.mul Zm Zm) Zm) Bc) (pwR ratR r (ee (k + 1) + 1))) (CSGapN.dE E M)) := by
  have h1 : ratO.le ratR.zero ratR.one := one_nn
  have hZ0 : ratO.le ratR.zero Zm := ratO.le_trans _ _ _ hpz hZm
  have hU0 := GapWilsonLim.pw_nnG ratR ratO h1 u hu (ee k + 1)
  have hUR : ratO.le (pwR ratR u (ee k + 1)) (pwR ratR r (ee (k + 1) + 1)) := by
    have m := GapWilsonLim.pw_mono' ratR ratO h1 u (ratR.mul r r) hu hur (ee k + 1)
    rw [pw_sq r (ee k + 1), ← ee_succ k] at m
    exact m
  have hS : ratO.le ratR.zero (ratR.add (ratR.mul Bc (pwR ratR u (ee k + 1))) ε) :=
    TMZ.nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ hBc hU0) hε
  have hX : ratO.le ratR.zero
      (ratR.mul pz (ratR.mul (ratR.add (ratR.mul Bc (pwR ratR u (ee k + 1))) ε) (ratR.mul pz pz))) :=
    ratO.mul_nonneg _ _ hpz (ratO.mul_nonneg _ _ hS (ratO.mul_nonneg _ _ hpz hpz))
  have t1 := TMZ.nn_sub_of_le ratR ratO _ _ (le_of_double g _ hX hg)
  have t2 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (TMZ.nn_sub_of_le ratR ratO _ _ hZm)
    (TMZ.nn_add ratR ratO _ _ (TMZ.nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ hZ0 hZ0) (ratO.mul_nonneg _ _ hZ0 hpz))
      (ratO.mul_nonneg _ _ hpz hpz))) hS
  have t3 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ hZ0 hZ0) hZ0) hBc)
    (TMZ.nn_sub_of_le ratR ratO _ _ hUR)
  have t4 := TMZ.nn_sub_of_le ratR ratO _ _ hεE
  have h4E : ratO.le ratR.zero (ratR.add (ratR.add E E) (ratR.add E E)) :=
    TMZ.nn_add ratR ratO _ _ (TMZ.nn_add ratR ratO _ _ hE hE) (TMZ.nn_add ratR ratO _ _ hE hE)
  have t5 := ratO.mul_nonneg _ _ h4E (TMZ.nn_sub_of_le ratR ratO _ _ hM)
  have t7 := ratO.mul_nonneg _ _ h4E hE
  have s := TMZ.nn_add ratR ratO _ _ (TMZ.nn_add ratR ratO _ _ (TMZ.nn_add ratR ratO _ _ t1 t2)
    (TMZ.nn_add ratR ratO _ _ t3 t4)) (TMZ.nn_add ratR ratO _ _ (TMZ.nn_add ratR ratO _ _ t5 hE) t7)
  refine RatioGap.le_of_sub ratR ratO _ _ (TMZ.nn_eq ratR ratO _ _ ?_ s)
  unfold CSGapN.dE
  generalize pwR ratR u (ee k + 1) = U at s ⊢
  generalize pwR ratR r (ee (k + 1) + 1) = R at s ⊢
  lib_ring

/-- **a uniform bound of the centred correlation** -/
theorem gam_abs (z c m m' Zm : Q) (hZ : ratO.le ratR.zero Zm) (hz : TMZ.AbsLe ratR ratO Zm z)
    (hc : TMZ.AbsLe ratR ratO Zm c) (hm : TMZ.AbsLe ratR ratO Zm m) (hm' : TMZ.AbsLe ratR ratO Zm m') :
    TMZ.AbsLe ratR ratO (ratR.mul Zm (ratR.add (ratR.mul Zm Zm) (ratR.mul Zm Zm))) (CSCen.gam z m m' c) := by
  have hZZ : ratO.le ratR.zero (ratR.mul Zm Zm) := ratO.mul_nonneg _ _ hZ hZ
  have a1 := TMZ.abs_mul ratR ratO _ _ _ _ hz hc hZ
  have a2 := CombineGap.abs_neg ratR ratO _ _ (TMZ.abs_mul ratR ratO _ _ _ _ hm hm' hZ)
  have a3 := TMZ.abs_add ratR ratO _ _ _ _ a1 a2
  have a4 := TMZ.abs_mul ratR ratO _ _ _ _ hz a3 (TMZ.nn_add ratR ratO _ _ hZZ hZZ)
  unfold CSCen.gam
  exact a4

end CSHcl

#print axioms CSHcl.pw_sq
#print axioms CSHcl.le_of_double
#print axioms CSHcl.hcl_alg
#print axioms CSHcl.gam_abs
