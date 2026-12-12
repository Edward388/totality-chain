/-
  ym/WilsonGood — T45, G70 for β ≤ 2: the normalised truncated SU(2) Wilson weight wl(t, Kk, L) is v-good
  (L1Full.Good: nonnegative, nonzero inside its length, VV at every index, base condition) for 0 < t ≤ 1,
  every truncation Kk and every length L.
  With A_m = c_m/(m+1): the Turán inequality A_m A_{m+2} <= A_{m+1}² (WilsonTuranF.A_turan) and the ratio bound
  (m+2) A_{m+1} <= t A_m (A_ratio) give (c_m + c_{m+2}) c_{m+2} <= c_{m+1}² because (m+1)(m+3) + t² <= (m+2)²,
  and c_1 <= t c_0 <= c_0 gives the base condition. Lean 4 core only, no axioms.
-/
import ym.WilsonANon
import ym.WilsonCone
import ym.RatioStep

namespace WilsonGood

open YMChain LinkIntegral SU2Char QBinom HeatPair SU2CharExp

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

/-- (m+2) A_{m+1} ≤ t A_m for t ≥ 0 -/
theorem A_ratio (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht0 : O.le K.zero t) (m Kk : Nat) :
    O.le (K.mul (cN K (m + 2)) (WilsonTuranF.A K O F t (m + 1) Kk)) (K.mul t (WilsonTuranF.A K O F t m Kk)) := by
  unfold WilsonTuranF.A
  rw [WilsonTuranF.ev_pL, WilsonTuranF.ev_pL]
  have tt0 : O.le K.zero (K.mul t t) := O.mul_nonneg _ _ ht0 ht0
  have hs := SecondRingC1.sumN_mono K O
    (fun k => K.mul (cN K (m + 2)) (K.mul (WilsonTuranF.α K O F (m + 1) k) (pwR K (K.mul t t) k)))
    (fun k => K.mul (WilsonTuranF.α K O F m k) (pwR K (K.mul t t) k)) (fun k => by
      have a0 : O.le K.zero (WilsonTuranF.α K O F (m + 1) k) := by
        unfold WilsonTuranF.α
        have hD := WilsonTuranF.fpos K O h1 h10 k (m + 1 + k + 1)
        exact F.inv_pos _ hD.1 hD.2
      have c2 : O.le (cN K (m + 2)) (cN K (m + k + 2)) := cN_mono K O h1 _ _ (by
        rw [show m + k + 2 = m + 2 + k by lib_nat]; exact Nat.le_add_right _ _)
      have w := O.mul_le_mul_right _ _ (K.mul (WilsonTuranF.α K O F (m + 1) k) (pwR K (K.mul t t) k)) c2
        (O.mul_nonneg _ _ a0 (AreaLower.pw_nn K O _ tt0 h1 k))
      refine O.le_trans _ _ _ w (TripleE.le_of_eq' K O _ _ ?_)
      rw [← WilsonANon.alpha_step K O F h1 h10 m k]
      lib_ring) Kk
  have tm := AreaLower.pw_nn K O t ht0 h1 m
  have w := O.mul_le_mul_right _ _ (K.mul t (pwR K t m)) hs (O.mul_nonneg _ _ ht0 tm)
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ w (TripleE.le_of_eq' K O _ _ ?_))
  · show K.mul (cN K (m + 2)) (K.mul (K.mul (pwR K t m) t) _) = _
    rw [sumN_mul]
    lib_ring
  · lib_ring

theorem sq_le (h1 : O.le K.zero K.one) (u v : R) (hu : O.le K.zero u) (huv : O.le u v) : O.le (K.mul u u) (K.mul v v) :=
  DecVV.sq_mono K O u v hu huv

/-- **(c_m + c_{m+2}) c_{m+2} ≤ c_{m+1}²** for 0 ≤ t ≤ 1 -/
theorem vv_strong (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht0 : O.le K.zero t) (ht1 : O.le t K.one)
    (m Kk : Nat) :
    O.le (K.mul (K.add (cS K O F t m Kk) (cS K O F t (m + 2) Kk)) (cS K O F t (m + 2) Kk))
      (K.mul (cS K O F t (m + 1) Kk) (cS K O F t (m + 1) Kk)) := by
  have nn := fun j => cN_nn K O h1 j
  have Ann : ∀ j, O.le K.zero (WilsonTuranF.A K O F t j Kk) := fun j => by
    have := cN_nn K O h1 (j + 1)
    unfold WilsonTuranF.A
    rw [WilsonTuranF.ev_pL]
    refine O.mul_nonneg _ _ (AreaLower.pw_nn K O t ht0 h1 j) (OneFactor.sum_nn K O _ (fun k => ?_) Kk)
    have hD := WilsonTuranF.fpos K O h1 h10 k (j + k + 1)
    exact O.mul_nonneg _ _ (F.inv_pos _ hD.1 hD.2) (AreaLower.pw_nn K O _ (O.mul_nonneg _ _ ht0 ht0) h1 k)
  rw [WilsonTuranF.cS_eq K O F h1 h10 t m Kk, WilsonTuranF.cS_eq K O F h1 h10 t (m + 2) Kk,
    WilsonTuranF.cS_eq K O F h1 h10 t (m + 1) Kk]
  generalize ea : WilsonTuranF.A K O F t m Kk = a
  generalize eb : WilsonTuranF.A K O F t (m + 1) Kk = b
  generalize ed : WilsonTuranF.A K O F t (m + 2) Kk = d
  have T : O.le (K.mul a d) (K.mul b b) := by
    rw [← ea, ← eb, ← ed]; exact WilsonTuranF.A_turan K O F h1 h10 t ht0 m Kk
  have Rt : O.le (K.mul (cN K (m + 3)) d) (K.mul t b) := by
    rw [← eb, ← ed]; exact A_ratio K O F h1 h10 t ht0 (m + 1) Kk
  have a0 : O.le K.zero a := ea ▸ Ann m
  have b0 : O.le K.zero b := eb ▸ Ann (m + 1)
  have d0 : O.le K.zero d := ed ▸ Ann (m + 2)
  -- (cN3 d)² ≤ (t b)² ≤ b²
  have s1 := sq_le K O h1 _ _ (O.mul_nonneg _ _ (nn _) d0) Rt
  have tb : O.le (K.mul t b) b := by
    have := O.mul_le_mul_right _ _ b ht1 b0; rw [K.one_mul] at this; exact this
  have s2 := sq_le K O h1 _ _ (O.mul_nonneg _ _ ht0 b0) tb
  have S := O.le_trans _ _ _ s1 s2
  -- cN1 cN3 a d ≤ cN1 cN3 b²
  have T2 := O.mul_le_mul_right _ _ (K.mul (cN K (m + 1)) (cN K (m + 3))) T (O.mul_nonneg _ _ (nn _) (nn _))
  have sum := O.add_le_add _ _ _ _ T2 S
  have nat : (m + 1) * (m + 3) + 1 = (m + 2) * (m + 2) := by lib_nat
  have cn : K.add (K.mul (cN K (m + 1)) (cN K (m + 3))) K.one = K.mul (cN K (m + 2)) (cN K (m + 2)) := by
    rw [← cN_mul, ← cN_mul, ← nat, cN_add]; unfold cN; lib_ring
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ sum (TripleE.le_of_eq' K O _ _ ?_))
  · show K.mul (K.add (K.mul (cN K (m + 1)) a) (K.mul (cN K (m + 3)) d)) (K.mul (cN K (m + 3)) d) = _
    lib_ring
  · show _ = K.mul (K.mul (cN K (m + 2)) b) (K.mul (cN K (m + 2)) b)
    rw [show K.mul (K.mul (cN K (m + 2)) b) (K.mul (cN K (m + 2)) b) = K.mul (K.mul (cN K (m + 2)) (cN K (m + 2))) (K.mul b b) by lib_ring,
      ← cn]
    lib_ring

/-- c_1 ≤ t c_0 -/
theorem c1_le (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht0 : O.le K.zero t) (Kk : Nat) :
    O.le (cS K O F t 1 Kk) (K.mul t (cS K O F t 0 Kk)) := by
  rw [WilsonTuranF.cS_eq K O F h1 h10 t 1 Kk, WilsonTuranF.cS_eq K O F h1 h10 t 0 Kk]
  have r := A_ratio K O F h1 h10 t ht0 0 Kk
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ r (TripleE.le_of_eq' K O _ _ ?_))
  · show K.mul (cN K 2) (WilsonTuranF.A K O F t 1 Kk) = _; rfl
  · show _ = K.mul t (K.mul (cN K 1) (WilsonTuranF.A K O F t 0 Kk))
    rw [show cN K 1 = K.one by unfold cN; lib_ring]; lib_ring

/-- c_n ≠ 0 for t ≠ 0 and at least one term -/
theorem c_ne (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht0 : O.le K.zero t) (htne : t ≠ K.zero)
    (n Kk : Nat) : cS K O F t n (Kk + 1) ≠ K.zero := by
  rw [WilsonTuranF.cS_sum, sumN_shift K]
  have t0 : term K O F t n 0 ≠ K.zero := by
    rw [WilsonTuranF.term_eq K O F h1 h10 t n 0]
    have hD := WilsonTuranF.fpos K O h1 h10 0 (n + 0 + 1)
    have hp : pwR K t n ≠ K.zero := HeatGood.pw_ne K O h1 t ht0 htne h10 n
    have ha : WilsonTuranF.α K O F n 0 ≠ K.zero := OField.inv_ne K O F _ hD.2 h10
    have h0 : pwR K (K.mul t t) 0 = K.one := rfl
    rw [h0]
    exact FlowStep.mul_ne K O F h10 _ _ (DimRow.cN_pos K O h1 h10 n)
      (FlowStep.mul_ne K O F h10 _ _ hp (FlowStep.mul_ne K O F h10 _ _ ha h10))
  have rest : O.le K.zero (sumN K (fun k => term K O F t n (k + 1)) Kk) :=
    OneFactor.sum_nn K O _ (fun k => term_nn K O F h1 h10 t ht0 n (k + 1)) Kk
  have T0 := term_nn K O F h1 h10 t ht0 n 0
  exact L1Full.ne_of_ge K O _ _ T0 (by
    have := O.add_le_add _ _ _ _ (O.le_refl (term K O F t n 0)) rest
    rw [show K.add (term K O F t n 0) K.zero = term K O F t n 0 by lib_ring] at this
    exact this) t0

theorem len_lmap (f : Nat → R) : ∀ m L, (MigdalCone.lmap f m L).length = L
  | _, 0 => rfl
  | m, L + 1 => by
    show (MigdalCone.lmap f (m + 1) L).length + 1 = L + 1
    rw [len_lmap f (m + 1) L]

theorem cS_nn (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht0 : O.le K.zero t) (n Kk : Nat) :
    O.le K.zero (cS K O F t n Kk) := by
  rw [WilsonTuranF.cS_sum]
  exact OneFactor.sum_nn K O _ (fun k => term_nn K O F h1 h10 t ht0 n k) Kk

theorem le_add_self (x y : R) (hy : O.le K.zero y) : O.le x (K.add x y) := by
  have := O.add_le_add _ _ _ _ (O.le_refl x) hy
  rw [show K.add x K.zero = x by lib_ring] at this; exact this

/-- **the normalised truncated Wilson weight is v-good for 0 < t ≤ 1 (β ≤ 2)**, every truncation and length -/
theorem wl_good (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht0 : O.le K.zero t) (ht1 : O.le t K.one)
    (htne : t ≠ K.zero) (Kk L : Nat) : L1Full.Good K O (WilsonCone.wl K O F t Kk L) := by
  have c0 := cS_nn K O F h1 h10 t ht0 0 (Kk + 1)
  have c0ne := c_ne K O F h1 h10 t ht0 htne 0 Kk
  have i0 := F.inv_pos _ c0 c0ne
  have co_in : ∀ n, n < L → co K (WilsonCone.wl K O F t Kk L) n
      = K.mul (cS K O F t n (Kk + 1)) (F.inv (cS K O F t 0 (Kk + 1))) := fun n hn => by
    unfold WilsonCone.wl
    rw [RatioStep.co_lmap K _ L 0 n hn, Nat.zero_add]
  have co_out : ∀ n, L ≤ n → co K (WilsonCone.wl K O F t Kk L) n = K.zero := fun n hn => by
    unfold WilsonCone.wl
    exact RatioStep.co_lmap_ge K _ L 0 n hn
  have gnn : ∀ n, O.le K.zero (K.mul (cS K O F t n (Kk + 1)) (F.inv (cS K O F t 0 (Kk + 1)))) := fun n =>
    O.mul_nonneg _ _ (cS_nn K O F h1 h10 t ht0 n (Kk + 1)) i0
  have Znn : ∀ n, O.le K.zero (co K (WilsonCone.wl K O F t Kk L) n) := fun n => by
    cases Nat.lt_or_ge n L with
    | inl h => rw [co_in n h]; exact gnn n
    | inr h => rw [co_out n h]; exact O.le_refl _
  refine ⟨Znn, fun j hj => ?_, fun m => ?_, ?_⟩
  · have hjL : j < L := by
      have := hj; unfold WilsonCone.wl at this; rw [len_lmap] at this; exact this
    rw [co_in j hjL]
    exact FlowStep.mul_ne K O F h10 _ _ (c_ne K O F h1 h10 t ht0 htne j Kk) (OField.inv_ne K O F _ c0ne h10)
  · unfold HalfRatio.VV
    cases Nat.lt_or_ge (m + 2) L with
    | inr h =>
      rw [co_out (m + 2) h, show K.mul (K.add (co K (WilsonCone.wl K O F t Kk L) m) K.zero) K.zero = K.zero by lib_ring]
      exact O.mul_nonneg _ _ (TopLC.add_nn K O _ _ (Znn _) (Znn _)) (Znn _)
    | inl h =>
      rw [co_in m (Nat.lt_of_le_of_lt (Nat.le_add_right m 2) h),
        co_in (m + 2) h, co_in (m + 1) (Nat.lt_of_le_of_lt (Nat.le_add_right (m + 1) 1) h)]
      have v := vv_strong K O F h1 h10 t ht0 ht1 m (Kk + 1)
      have w := O.mul_le_mul_right _ _ (K.mul (F.inv (cS K O F t 0 (Kk + 1))) (F.inv (cS K O F t 0 (Kk + 1)))) v
        (O.mul_nonneg _ _ i0 i0)
      have z3 := Znn (m + 3)
      have g1 := gnn (m + 1)
      have ext : O.le (K.mul (K.mul (cS K O F t (m + 1) (Kk + 1)) (F.inv (cS K O F t 0 (Kk + 1))))
          (K.mul (cS K O F t (m + 1) (Kk + 1)) (F.inv (cS K O F t 0 (Kk + 1)))))
          (K.mul (K.add (K.mul (cS K O F t (m + 1) (Kk + 1)) (F.inv (cS K O F t 0 (Kk + 1)))) (co K (WilsonCone.wl K O F t Kk L) (m + 3)))
            (K.mul (cS K O F t (m + 1) (Kk + 1)) (F.inv (cS K O F t 0 (Kk + 1))))) := by
        exact O.mul_le_mul_right _ _ (K.mul (cS K O F t (m + 1) (Kk + 1)) (F.inv (cS K O F t 0 (Kk + 1))))
          (le_add_self K O _ _ z3) g1
      refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ w (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) ext))
      · lib_ring
      · lib_ring
  · cases Nat.lt_or_ge 1 L with
    | inr h =>
      rw [co_out 1 h, show K.mul K.zero K.zero = K.zero by lib_ring]
      exact O.mul_nonneg _ _ (TopLC.add_nn K O _ _ (Znn _) (Znn _)) (Znn _)
    | inl h =>
      rw [co_in 1 h, co_in 0 (Nat.lt_of_succ_lt h)]
      have a := c1_le K O F h1 h10 t ht0 (Kk + 1)
      have b : O.le (K.mul t (cS K O F t 0 (Kk + 1))) (cS K O F t 0 (Kk + 1)) := by
        have := O.mul_le_mul_right _ _ (cS K O F t 0 (Kk + 1)) ht1 c0; rw [K.one_mul] at this; exact this
      have c := O.mul_le_mul_right _ _ (F.inv (cS K O F t 0 (Kk + 1))) (O.le_trans _ _ _ a b) i0
      have s := DecVV.sq_mono K O _ _ (gnn 1) c
      have z2 := Znn 2
      refine O.le_trans _ _ _ s ?_
      exact O.mul_le_mul_right _ _ (K.mul (cS K O F t 0 (Kk + 1)) (F.inv (cS K O F t 0 (Kk + 1))))
        (le_add_self K O _ _ z2) (gnn 0)

end WilsonGood

#print axioms WilsonGood.A_ratio
#print axioms WilsonGood.sq_le
#print axioms WilsonGood.vv_strong
#print axioms WilsonGood.c1_le
#print axioms WilsonGood.c_ne
#print axioms WilsonGood.len_lmap
#print axioms WilsonGood.cS_nn
#print axioms WilsonGood.le_add_self
#print axioms WilsonGood.wl_good
