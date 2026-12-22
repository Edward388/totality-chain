/-
  ym/TuranSeg — T45, MK-dec step N1 (v-goodness of the three-piece reference list), first part.
    vv_turan   VV at m (HalfRatio.VV: (x_m + x_{m+2}) x_{m+2} ≤ (x_{m+1} + x_{m+3}) x_{m+1}) is the same as
               D_{m+2} ≤ D_{m+1} for the Turán defect D_k = x_k² − x_{k−1} x_{k+1}
    bern       x^n (1 + n(1 − x)) ≤ 1 for 0 ≤ x ≤ 1
    seg        **one step of a segment**: if 0 ≤ ρ ≤ 1, κ ≥ 0, n = 2κ + 3 and r² ≤ ρ^n, then
               r² ((κ+2)² − (κ+1)(κ+3)ρ) ≤ (κ+1)² − κ(κ+2)ρ
  For x_k = (k+1) u_k with u_{k+1}/u_k = r_k and r_k/r_{k−1} = ρ this is D_{k+1} ≤ D_k divided by u_k²; on every piece of the
  reference list r_k² ≤ ρ^{2k+3} holds with the piece's ρ (heat: equality; middle piece: from q₁ ≤ q₀ and c ≤ 1).
  Lean 4 core only, no axioms.
-/
import ym.UVRec
import ym.HalfRatio
import ym.TMZ
import ym.TripleE
import ym.AreaLower
import ym.SU2CharExp

namespace TuranSeg

open YMChain LinkIntegral SU2Char UVRec

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- the Turán defect at k + 1 -/
def D (x : Nat → R) (k : Nat) : R := K.add (K.mul (x (k + 1)) (x (k + 1))) (K.neg (K.mul (x k) (x (k + 2))))

/-- **VV is the decrease of the Turán defect** -/
theorem vv_turan (x : Nat → R) (m : Nat) : HalfRatio.VV K O x m ↔ O.le (D K x (m + 1)) (D K x m) := by
  unfold HalfRatio.VV D
  show _ ↔ O.le (K.add (K.mul (x (m + 2)) (x (m + 2))) (K.neg (K.mul (x (m + 1)) (x (m + 3)))))
    (K.add (K.mul (x (m + 1)) (x (m + 1))) (K.neg (K.mul (x m) (x (m + 2)))))
  constructor
  · intro h
    exact of_cert K O _ _ _ (to_sub K O _ _ h) (by lib_ring)
  · intro h
    exact of_cert K O _ _ _ (to_sub K O _ _ h) (by lib_ring)

/-- **x^n (1 + n y) ≤ 1** when x + y = 1, x, y ≥ 0 -/
theorem bern (h1 : O.le K.zero K.one) (x y : R) (hx : O.le K.zero x) (hy : O.le K.zero y) (hxy : K.add x y = K.one) :
    ∀ n, O.le (K.mul (pwR K x n) (K.add K.one (K.mul (cN K n) y))) K.one
  | 0 => by
    show O.le (K.mul K.one (K.add K.one (K.mul (cN K 0) y))) K.one
    have e : K.mul K.one (K.add K.one (K.mul (cN K 0) y)) = K.one := by
      show K.mul K.one (K.add K.one (K.mul (LibRing.castN K 0) y)) = K.one
      unfold LibRing.castN
      lib_ring
    rw [e]
    exact O.le_refl _
  | n + 1 => by
    have ih := bern h1 x y hx hy hxy n
    have P := AreaLower.pw_nn K O x hx h1 n
    have c := SU2CharExp.cN_nn K O h1 n
    have ex : x = K.add K.one (K.neg y) := by rw [← hxy]; lib_ring
    have e1 : cN K (n + 1) = K.add (cN K n) K.one := by
      unfold SU2Char.cN
      show K.add K.one _ = _
      lib_ring
    refine O.le_trans _ _ _ ?_ ih
    show O.le (K.mul (K.mul (pwR K x n) x) (K.add K.one (K.mul (cN K (n + 1)) y))) _
    rw [e1]
    generalize pwR K x n = Q at P ⊢
    generalize cN K n = C at c ⊢
    have q := O.mul_nonneg _ _ P (O.mul_nonneg _ _ (TMZ.nn_add K O _ _ c h1) (O.mul_nonneg _ _ hy hy))
    rw [ex]
    exact of_cert K O _ _ _ q (by lib_ring)

/-- **one step of a segment** -/
theorem seg (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (κ y ρ r2 : R) (n : Nat) (hκ : O.le K.zero κ)
    (hy : O.le K.zero y) (hρ : O.le K.zero ρ) (hρy : K.add ρ y = K.one)
    (hn : cN K n = K.add (K.add κ κ) (K.add (K.add K.one K.one) K.one)) (hr : O.le r2 (pwR K ρ n)) :
    O.le (K.mul r2 (K.add (K.mul (K.add κ (K.add K.one K.one)) (K.add κ (K.add K.one K.one)))
        (K.neg (K.mul (K.mul (K.add κ K.one) (K.add κ (K.add (K.add K.one K.one) K.one))) ρ))))
      (K.add (K.mul (K.add κ K.one) (K.add κ K.one)) (K.neg (K.mul (K.mul κ (K.add κ (K.add K.one K.one))) ρ))) := by
  have eρ : ρ = K.add K.one (K.neg y) := by rw [← hρy]; lib_ring
  have b := bern K O h1 ρ y hρ hy hρy n
  rw [hn] at b
  generalize pwR K ρ n = P at b hr
  rw [eρ]
  -- A = 1 + (κ+1)(κ+3) y ≥ 0, N = 1 + (2κ+3) y ≥ 1
  have A0 : O.le K.zero (K.add K.one (K.mul (K.mul (K.add κ K.one) (K.add κ (K.add (K.add K.one K.one) K.one))) y)) :=
    TMZ.nn_add K O _ _ h1 (O.mul_nonneg _ _ (O.mul_nonneg _ _ (TMZ.nn_add K O _ _ hκ h1)
      (TMZ.nn_add K O _ _ hκ (TMZ.nn_add K O _ _ (TMZ.nn_add K O _ _ h1 h1) h1))) hy)
  have N1 : O.le K.one (K.add K.one (K.mul (K.add (K.add κ κ) (K.add (K.add K.one K.one) K.one)) y)) :=
    of_cert K O _ _ _ (O.mul_nonneg _ _ (TMZ.nn_add K O _ _ (TMZ.nn_add K O _ _ hκ hκ)
      (TMZ.nn_add K O _ _ (TMZ.nn_add K O _ _ h1 h1) h1)) hy) (by lib_ring)
  generalize hN : K.add K.one (K.mul (K.add (K.add κ κ) (K.add (K.add K.one K.one) K.one)) y) = N at b N1
  have N0 : O.le K.zero N := O.le_trans _ _ _ h1 N1
  have Nne : N ≠ K.zero := fun e => h10 (O.le_antisymm _ _ (by rw [← e]; exact N1) h1)
  -- r2·A ≤ P·A, and P·A·N ≤ A ≤ B·N
  have s1 := O.mul_le_mul_right _ _ _ hr A0
  have s2 := O.mul_le_mul_right _ _ _ b A0
  apply O.pos_cancel _ _ N N0 Nne
  have s3 := O.mul_le_mul_right _ _ _ s1 N0
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ s3 (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_)
    (O.le_trans _ _ _ s2 ?_)))
  · lib_ring
  · lib_ring
  · rw [← hN]
    exact of_cert K O _ _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (TMZ.nn_add K O _ _ (TMZ.nn_add K O _ _ hκ hκ)
      (TMZ.nn_add K O _ _ (TMZ.nn_add K O _ _ h1 h1) h1)) (O.mul_nonneg _ _ hκ (TMZ.nn_add K O _ _ hκ (TMZ.nn_add K O _ _ h1 h1))))
      (O.mul_nonneg _ _ hy hy)) (by lib_ring)

end TuranSeg

#print axioms TuranSeg.vv_turan
#print axioms TuranSeg.bern
#print axioms TuranSeg.seg
