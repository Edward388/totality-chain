/-
  ym/TuranSeg2 — T45, MK-dec step N1, the second kink: one step of the reference list where the ratio-of-ratios drops.
    seg2   with ρ + y = 1, n = 2κ + 3, r² ≤ ρ^n, ρ' ≤ ρ + δ and the drop allowance
             κ(κ+2) δ N₂ ≤ y² (n(n+1) + 2nκ(κ+2)),   N₂ = 2 + 2ny + n(n+1)y²,
           one has r² ((κ+2)² − (κ+1)(κ+3)ρ) ≤ (κ+1)² − κ(κ+2)ρ',
  i.e. (TuranSeg.vv_turan) the Turán defect still decreases although the ratio-of-ratios goes down from ρ' to ρ.
  The allowance is δ ≈ 2κy²: the drop from p₀ to p₀² is spread over about 1/(2κy) steps (switchadv.py: 16 steps suffice in
  every adversarial case tested, a sudden drop fails).  The proof uses the second-order Bernoulli bound (ym/Bern2).
  Lean 4 core only, no axioms.
-/
import ym.Bern2

namespace TuranSeg2

open YMChain LinkIntegral SU2Char UVRec

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem seg2 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (κ y ρ ρ' δ r2 : R) (n : Nat) (hκ : O.le K.zero κ)
    (hy : O.le K.zero y) (hρ : O.le K.zero ρ) (hρy : K.add ρ y = K.one)
    (hn : cN K n = K.add (K.add κ κ) (K.add (K.add K.one K.one) K.one)) (hr : O.le r2 (pwR K ρ n))
    (hd : O.le ρ' (K.add ρ δ))
    (hδ : O.le (K.mul (K.mul κ (K.add κ (K.add K.one K.one))) (K.mul δ
        (K.add (K.add K.one K.one) (K.add (K.mul (K.add (cN K n) (cN K n)) y) (K.mul (K.mul (cN K n) (K.add (cN K n) K.one)) (K.mul y y))))))
      (K.mul (K.mul y y) (K.add (K.mul (cN K n) (K.add (cN K n) K.one))
        (K.mul (K.add (cN K n) (cN K n)) (K.mul κ (K.add κ (K.add K.one K.one))))))) :
    O.le (K.mul r2 (K.add (K.mul (K.add κ (K.add K.one K.one)) (K.add κ (K.add K.one K.one)))
        (K.neg (K.mul (K.mul (K.add κ K.one) (K.add κ (K.add (K.add K.one K.one) K.one))) ρ))))
      (K.add (K.mul (K.add κ K.one) (K.add κ K.one)) (K.neg (K.mul (K.mul κ (K.add κ (K.add K.one K.one))) ρ'))) := by
  have b := Bern2.bern2 K O h1 ρ y hρ hy hρy n
  unfold Bern2.B at b
  rw [hn] at b hδ
  generalize pwR K ρ n = P at b hr
  have eρ : ρ = K.add K.one (K.neg y) := by rw [← hρy]; lib_ring
  subst eρ
  have k2 : O.le K.zero (K.mul κ (K.add κ (K.add K.one K.one))) :=
    O.mul_nonneg _ _ hκ (TMZ.nn_add K O _ _ hκ (TMZ.nn_add K O _ _ h1 h1))
  have m3 : O.le K.zero (K.add (K.add κ κ) (K.add (K.add K.one K.one) K.one)) :=
    TMZ.nn_add K O _ _ (TMZ.nn_add K O _ _ hκ hκ) (TMZ.nn_add K O _ _ (TMZ.nn_add K O _ _ h1 h1) h1)
  have m4 : O.le K.zero (K.add (K.add (K.add κ κ) (K.add (K.add K.one K.one) K.one)) K.one) := TMZ.nn_add K O _ _ m3 h1
  have A0 : O.le K.zero (K.add K.one (K.mul (K.mul (K.add κ K.one) (K.add κ (K.add (K.add K.one K.one) K.one))) y)) :=
    TMZ.nn_add K O _ _ h1 (O.mul_nonneg _ _ (O.mul_nonneg _ _ (TMZ.nn_add K O _ _ hκ h1)
      (TMZ.nn_add K O _ _ hκ (TMZ.nn_add K O _ _ (TMZ.nn_add K O _ _ h1 h1) h1))) hy)
  have N2 : O.le (K.add K.one K.one) (K.add (K.add K.one K.one) (K.add (K.mul (K.add (K.add (K.add κ κ) (K.add (K.add K.one K.one) K.one)) (K.add (K.add κ κ) (K.add (K.add K.one K.one) K.one))) y)
      (K.mul (K.mul (K.add (K.add κ κ) (K.add (K.add K.one K.one) K.one)) (K.add (K.add (K.add κ κ) (K.add (K.add K.one K.one) K.one)) K.one)) (K.mul y y)))) :=
    of_cert K O _ _ _ (TMZ.nn_add K O _ _ (O.mul_nonneg _ _ (TMZ.nn_add K O _ _ m3 m3) hy)
      (O.mul_nonneg _ _ (O.mul_nonneg _ _ m3 m4) (O.mul_nonneg _ _ hy hy))) (by lib_ring)
  generalize hN : K.add (K.add K.one K.one) (K.add (K.mul (K.add (K.add (K.add κ κ) (K.add (K.add K.one K.one) K.one)) (K.add (K.add κ κ) (K.add (K.add K.one K.one) K.one))) y)
      (K.mul (K.mul (K.add (K.add κ κ) (K.add (K.add K.one K.one) K.one)) (K.add (K.add (K.add κ κ) (K.add (K.add K.one K.one) K.one)) K.one)) (K.mul y y))) = N at b N2 hδ
  have two0 : O.le K.zero (K.add K.one K.one) := TMZ.nn_add K O _ _ h1 h1
  have N0 : O.le K.zero N := O.le_trans _ _ _ two0 N2
  have Nne : N ≠ K.zero := by
    intro e
    rw [e] at N2
    have t : O.le K.one K.zero := O.le_trans _ _ _ (of_cert K O _ _ _ h1 (by lib_ring)) N2
    exact h10 (O.le_antisymm _ _ t h1)
  apply O.pos_cancel _ _ N N0 Nne
  have s1 := O.mul_le_mul_right _ _ _ (O.mul_le_mul_right _ _ _ hr A0) N0
  have s2 := O.mul_le_mul_right _ _ _ b A0
  have c3 : O.le K.zero (K.mul (K.mul (K.mul y (K.mul y y)) (K.mul κ (K.add κ (K.add K.one K.one))))
      (K.mul (K.add (K.add κ κ) (K.add (K.add K.one K.one) K.one)) (K.add (K.add (K.add κ κ) (K.add (K.add K.one K.one) K.one)) K.one))) :=
    O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ hy (O.mul_nonneg _ _ hy hy)) k2) (O.mul_nonneg _ _ m3 m4)
  have s3 : O.le (K.mul (K.add K.one K.one) (K.add K.one (K.mul (K.mul (K.add κ K.one) (K.add κ (K.add (K.add K.one K.one) K.one))) y)))
      (K.mul (K.add (K.add (K.mul (K.add κ K.one) (K.add κ K.one)) (K.neg (K.mul (K.mul κ (K.add κ (K.add K.one K.one))) (K.add K.one (K.neg y)))))
        (K.neg (K.mul (K.mul κ (K.add κ (K.add K.one K.one))) δ))) N) := by
    rw [← hN]
    rw [← hN] at hδ
    exact of_cert K O _ _ _ (TMZ.nn_add K O _ _ (to_sub K O _ _ hδ) c3) (by lib_ring)
  have s4 : O.le (K.mul (K.add (K.add (K.mul (K.add κ K.one) (K.add κ K.one)) (K.neg (K.mul (K.mul κ (K.add κ (K.add K.one K.one))) (K.add K.one (K.neg y)))))
        (K.neg (K.mul (K.mul κ (K.add κ (K.add K.one K.one))) δ))) N)
      (K.mul (K.add (K.mul (K.add κ K.one) (K.add κ K.one)) (K.neg (K.mul (K.mul κ (K.add κ (K.add K.one K.one))) ρ'))) N) :=
    of_cert K O _ _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ k2 (to_sub K O _ _ hd)) N0) (by lib_ring)
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ s1 (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_)
    (O.le_trans _ _ _ s2 (O.le_trans _ _ _ s3 s4))))
  · lib_ring
  · lib_ring

end TuranSeg2

#print axioms TuranSeg2.seg2
