/-
  ym/WilsonHeatStart — T45, G78d′ piece: the termwise Bessel ratio bound for the truncated SU(2) Wilson weight,
  valid for every t ≥ 0 and every truncation Kk:  (m+2)·A_{m+1} ≤ t·A_m, i.e. (m+1)·c_{m+1} ≤ t·c_m
  (c_m = (m+1)·A_m). Termwise: α(m+1,k)·(m+k+2) = α(m,k) and m+2 ≤ m+k+2. Used for the large characters of the
  comparison of the Wilson start with a heat list. Lean 4 core only, no axioms.
-/
import ym.WilsonANon

namespace WilsonHeatStart

open YMChain LinkIntegral SU2Char QBinom HeatPair SU2CharExp

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

/-- **termwise ratio bound**: (m+2)·A_{m+1} ≤ t·A_m for every t ≥ 0 -/
theorem A_ratio (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht0 : O.le K.zero t) (m Kk : Nat) :
    O.le (K.mul (cN K (m + 2)) (WilsonTuranF.A K O F t (m + 1) Kk)) (K.mul t (WilsonTuranF.A K O F t m Kk)) := by
  unfold WilsonTuranF.A
  rw [WilsonTuranF.ev_pL, WilsonTuranF.ev_pL]
  have tt0 : O.le K.zero (K.mul t t) := O.mul_nonneg _ _ ht0 ht0
  have hs := SecondRingC1.sumN_mono K O
    (fun k => K.mul (cN K (m + 2)) (K.mul t (K.mul (WilsonTuranF.α K O F (m + 1) k) (pwR K (K.mul t t) k))))
    (fun k => K.mul t (K.mul (WilsonTuranF.α K O F m k) (pwR K (K.mul t t) k))) (fun k => by
      have a0 : O.le K.zero (WilsonTuranF.α K O F (m + 1) k) := by
        unfold WilsonTuranF.α
        have hD := WilsonTuranF.fpos K O h1 h10 k (m + 1 + k + 1)
        exact F.inv_pos _ hD.1 hD.2
      have c : O.le (cN K (m + 2)) (cN K (m + k + 2)) :=
        cN_mono K O h1 (m + 2) (m + k + 2) (Nat.succ_le_succ (Nat.succ_le_succ (Nat.le_add_right m k)))
      have w := O.mul_le_mul_right _ _ (K.mul t (K.mul (WilsonTuranF.α K O F (m + 1) k) (pwR K (K.mul t t) k))) c
        (O.mul_nonneg _ _ ht0 (O.mul_nonneg _ _ a0 (AreaLower.pw_nn K O _ tt0 h1 k)))
      refine O.le_trans _ _ _ w (TripleE.le_of_eq' K O _ _ ?_)
      rw [← WilsonANon.alpha_step K O F h1 h10 m k]
      lib_ring) Kk
  have tm := AreaLower.pw_nn K O t ht0 h1 m
  have w := O.mul_le_mul_right _ _ (pwR K t m) hs tm
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ w (TripleE.le_of_eq' K O _ _ ?_))
  · show K.mul (cN K (m + 2)) (K.mul (K.mul (pwR K t m) t) _) = _
    rw [sumN_mul, sumN_mul]
    lib_ring
  · rw [sumN_mul]
    lib_ring

/-- **the Wilson coefficients**: (m+1)·c_{m+1} ≤ t·c_m for every t ≥ 0 and every truncation -/
theorem cS_ratio (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht0 : O.le K.zero t) (m Kk : Nat) :
    O.le (K.mul (cN K (m + 1)) (cS K O F t (m + 1) Kk)) (K.mul t (cS K O F t m Kk)) := by
  rw [WilsonTuranF.cS_eq K O F h1 h10 t (m + 1) Kk, WilsonTuranF.cS_eq K O F h1 h10 t m Kk]
  have a := A_ratio K O F h1 h10 t ht0 m Kk
  have w := O.mul_le_mul_right _ _ (cN K (m + 1)) a (cN_nn K O h1 (m + 1))
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ w (TripleE.le_of_eq' K O _ _ ?_))
  · rw [show m + 1 + 1 = m + 2 from rfl]
    lib_ring
  · lib_ring

/-- **LR step from the termwise ratio**: (n+1)c′ ≤ t·c and t·K₀ ≤ (n+1)·K₁ (c, K₀ ≥ 0) give c′·K₀ ≤ c·K₁ -/
theorem lr_from_ratio (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (n : Nat) (t c c' K0 K1 : R)
    (hc : O.le K.zero c) (hK0 : O.le K.zero K0)
    (hr : O.le (K.mul (cN K (n + 1)) c') (K.mul t c)) (hq : O.le (K.mul t K0) (K.mul (cN K (n + 1)) K1)) :
    O.le (K.mul c' K0) (K.mul c K1) := by
  have p := pos_of_ge_one K O h1 h10 (n + 1) (Nat.le_add_left 1 n)
  refine O.pos_cancel _ _ (cN K (n + 1)) p.1 p.2 ?_
  have a := O.mul_le_mul_right _ _ K0 hr hK0
  have b := O.mul_le_mul_right _ _ c hq hc
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ a (O.le_trans _ _ _
    (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ b (TripleE.le_of_eq' K O _ _ ?_))))
  · lib_ring
  · lib_ring
  · lib_ring

end WilsonHeatStart

#print axioms WilsonHeatStart.A_ratio
#print axioms WilsonHeatStart.cS_ratio
#print axioms WilsonHeatStart.lr_from_ratio
