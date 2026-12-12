/-
  ym/RatioSeq — T45, G78g route (B): the ratio sequence y_n = Y_{n+1}/Y_n of a v-good list Y of length L.
  It is nonnegative, nonincreasing (log-concavity, VGoodLC.good_lc; zero after the end), and satisfies the ratio
  form of VV, b(1 + ab) ≤ a(1 + bc), for every m with m + 2 < L (TailShoot.ratio_vv). These are the hypotheses of
  TailShoot.tail_cmp on the flow side. Lean 4 core only, no axioms.
-/
import ym.TailShoot

namespace RatioSeq

open YMChain LinkIntegral SU2Char HeatPair

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

/-- the ratio sequence -/
def yr (Y : List R) (n : Nat) : R := K.mul (co K Y (n + 1)) (F.inv (co K Y n))

theorem yr_nn (Y : List R) (hg : L1Full.Good K O Y) (n : Nat) : O.le K.zero (yr K O F Y n) := by
  unfold yr
  cases Nat.lt_or_ge n Y.length with
  | inl h => exact O.mul_nonneg _ _ (hg.1 _) (F.inv_pos _ (hg.1 n) (hg.2.1 n h))
  | inr h =>
    rw [HeatLR.co_out K Y (n + 1) (Nat.le_succ_of_le h)]
    exact TripleE.le_of_eq' K O _ _ (by lib_ring)

/-- **the ratios decrease** -/
theorem yr_dec (Y : List R) (hg : L1Full.Good K O Y) (m : Nat) : O.le (yr K O F Y (m + 1)) (yr K O F Y m) := by
  unfold yr
  cases Nat.lt_or_ge (m + 1) Y.length with
  | inr h =>
    rw [HeatLR.co_out K Y (m + 1 + 1) (Nat.le_succ_of_le h)]
    refine O.le_trans _ K.zero _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) ?_
    cases Nat.lt_or_ge m Y.length with
    | inl h' => exact O.mul_nonneg _ _ (hg.1 _) (F.inv_pos _ (hg.1 m) (hg.2.1 m h'))
    | inr h' => rw [HeatLR.co_out K Y (m + 1) (Nat.le_succ_of_le h')]; exact TripleE.le_of_eq' K O _ _ (by lib_ring)
  | inl h =>
    have h' : m < Y.length := Nat.lt_of_succ_lt h
    have p0 := hg.1 m
    have n0 := hg.2.1 m h'
    have p1 := hg.1 (m + 1)
    have n1 := hg.2.1 (m + 1) h
    have lc : O.le (K.mul (co K Y m) (co K Y (m + 1 + 1))) (K.mul (co K Y (m + 1)) (co K Y (m + 1))) :=
      VGoodLC.good_lc K O Y hg m
    -- Y_{m+2}/Y_{m+1} ≤ Y_{m+1}/Y_m: multiply by Y_m Y_{m+1} > 0
    have P : O.le K.zero (K.mul (co K Y m) (co K Y (m + 1))) := O.mul_nonneg _ _ p0 p1
    have Pn : K.mul (co K Y m) (co K Y (m + 1)) ≠ K.zero := fun e => n1 (O.pos_mul_eq_zero _ _ p0 n0 e)
    refine O.pos_cancel _ _ _ P Pn ?_
    have e1 : K.mul (K.mul (co K Y (m + 1 + 1)) (F.inv (co K Y (m + 1)))) (K.mul (co K Y m) (co K Y (m + 1)))
        = K.mul (K.mul (co K Y m) (co K Y (m + 1 + 1))) (K.mul (co K Y (m + 1)) (F.inv (co K Y (m + 1)))) := by lib_ring
    have e2 : K.mul (K.mul (co K Y (m + 1)) (F.inv (co K Y m))) (K.mul (co K Y m) (co K Y (m + 1)))
        = K.mul (K.mul (co K Y (m + 1)) (co K Y (m + 1))) (K.mul (co K Y m) (F.inv (co K Y m))) := by lib_ring
    rw [e1, e2, F.mul_inv _ n1, F.mul_inv _ n0]
    exact O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) (O.le_trans _ _ _ lc (TripleE.le_of_eq' K O _ _ (by lib_ring)))

/-- **ratio VV** for m + 2 < L -/
theorem yr_vv (Y : List R) (hg : L1Full.Good K O Y) (m : Nat) (hm : m + 2 < Y.length) :
    O.le (K.mul (yr K O F Y (m + 1)) (K.add K.one (K.mul (yr K O F Y m) (yr K O F Y (m + 1)))))
      (K.mul (yr K O F Y m) (K.add K.one (K.mul (yr K O F Y (m + 1)) (yr K O F Y (m + 2))))) := by
  have h1 : m + 1 < Y.length := Nat.lt_trans (Nat.lt_succ_self _) hm
  have h0 : m < Y.length := Nat.lt_trans (Nat.lt_succ_self _) h1
  have vv := hg.2.2.1 m
  unfold HalfRatio.VV at vv
  unfold yr
  exact TailShoot.ratio_vv K O F (co K Y m) (co K Y (m + 1)) (co K Y (m + 2)) (co K Y (m + 3)) (hg.1 m) (hg.2.1 m h0)
    (hg.1 (m + 1)) (hg.2.1 (m + 1) h1) (hg.2.1 (m + 2) hm) vv
/-- **a coefficient bound gives a ratio bound**: Y_{n+1} ≤ σ·Y_n with Y_n > 0 gives yr Y n ≤ σ -/
theorem yr_le_of (Y : List R) (n : Nat) (σ : R) (p : O.le K.zero (co K Y n)) (nz : co K Y n ≠ K.zero)
    (h : O.le (co K Y (n + 1)) (K.mul σ (co K Y n))) : O.le (yr K O F Y n) σ := by
  unfold yr
  have ip := F.inv_pos _ p nz
  have w := O.mul_le_mul_right _ _ (F.inv (co K Y n)) h ip
  have e : K.mul (K.mul σ (co K Y n)) (F.inv (co K Y n)) = σ := by
    rw [show K.mul (K.mul σ (co K Y n)) (F.inv (co K Y n)) = K.mul σ (K.mul (co K Y n) (F.inv (co K Y n))) by lib_ring,
      F.mul_inv _ nz]
    lib_ring
  rw [e] at w
  exact w

/-- **ratio bound from two-sided bounds**: lo ≤ Y_n, Y_{n+1} ≤ up, up ≤ σ·lo, σ ≥ 0, Y_n > 0 give yr Y n ≤ σ
  (the junction hypothesis hN of RungB.rung_B / below_of_ref from the certified head bounds) -/
theorem yr_le_of_bounds (Y : List R) (n : Nat) (σ lo up : R) (p : O.le K.zero (co K Y n)) (nz : co K Y n ≠ K.zero)
    (hσ : O.le K.zero σ) (hlo : O.le lo (co K Y n)) (hup : O.le (co K Y (n + 1)) up)
    (hchk : O.le up (K.mul σ lo)) : O.le (yr K O F Y n) σ := by
  refine yr_le_of K O F Y n σ p nz (O.le_trans _ _ _ hup (O.le_trans _ _ _ hchk ?_))
  have w := O.mul_le_mul_right _ _ σ hlo hσ
  exact O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) (O.le_trans _ _ _ w (TripleE.le_of_eq' K O _ _ (by lib_ring)))

end RatioSeq

#print axioms RatioSeq.yr_nn
#print axioms RatioSeq.yr_dec
#print axioms RatioSeq.yr_vv
#print axioms RatioSeq.yr_le_of
#print axioms RatioSeq.yr_le_of_bounds
