/-
  ym/WilsonGoodT — T45, G76e: the truncated Wilson coefficients c_m = cS(t, m, Kk) satisfy, for t² ≤ Y,
    (general VV)  (c_m + c_{m+2}) c_{m+2} ≤ (c_{m+1} + c_{m+3}) c_{m+1}   (tail condition at Kk = K' + 2),
    (base)        c_1² ≤ (c_0 + c_2) c_0                                    (same tail condition),
    (strong VV)   (c_m + c_{m+2}) c_{m+2} ≤ c_{m+1}²                         (2Y ≤ m + 4, 4Y ≤ m + 2),
  obtained from the y-polynomial forms WilsonTailV.vv_poly, WilsonBaseT.base_poly, WilsonStrong.strong_vv by
  c_m = (m+1)·t^m·ev(pL_m)(t²) (WilsonTuranF.cS_eq). Lean 4 core only, no axioms.
-/
import ym.WilsonBaseT
import ym.WilsonStrong
import ym.WilsonGood
import ym.FlowStep

namespace WilsonGoodT

open YMChain LinkIntegral SU2Char QBinom HeatPair SU2CharExp

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

/-- **general VV for the truncated Wilson coefficients** -/
theorem cs_vv (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht0 : O.le K.zero t) (m K' : Nat)
    (htail : O.le (sumN K (fun i => K.mul (K.mul (cN K (2 ^ ((i + K' + 2) + (i + K' + 2))))
        (F.inv (cN K (fact (i + K' + 1) * fact (i + K' + 1))))) (pwR K (K.mul t t) (i + K' + 2))) (K' + 3)) K.one) :
    O.le (K.mul (K.add (cS K O F t m (K' + 2)) (cS K O F t (m + 2) (K' + 2))) (cS K O F t (m + 2) (K' + 2)))
      (K.mul (K.add (cS K O F t (m + 1) (K' + 2)) (cS K O F t (m + 3) (K' + 2))) (cS K O F t (m + 1) (K' + 2))) := by
  have v := WilsonTailV.vv_poly K O F h1 h10 m K' (K.mul t t) (O.mul_nonneg _ _ ht0 ht0) htail
  rw [SU2Wilson2D.ev_mulL, SU2Wilson2D.ev_mulL, SU2Wilson2D.ev_mulL, SU2Wilson2D.ev_mulL,
    cN_mul K (m + 1), cN_mul K (m + 3), cN_mul K (m + 2) (m + 2), cN_mul K (m + 2) (m + 4)] at v
  rw [WilsonTuranF.cS_eq K O F h1 h10 t m, WilsonTuranF.cS_eq K O F h1 h10 t (m + 2),
    WilsonTuranF.cS_eq K O F h1 h10 t (m + 1), WilsonTuranF.cS_eq K O F h1 h10 t (m + 3)]
  unfold WilsonTuranF.A
  show O.le (K.mul (K.add (K.mul (cN K (m + 1)) (K.mul (pwR K t m) (ev K (WilsonTuranF.pL K O F m (K' + 2)) (K.mul t t))))
        (K.mul (cN K (m + 3)) (K.mul (K.mul (K.mul (pwR K t m) t) t) (ev K (WilsonTuranF.pL K O F (m + 2) (K' + 2)) (K.mul t t)))))
      (K.mul (cN K (m + 3)) (K.mul (K.mul (K.mul (pwR K t m) t) t) (ev K (WilsonTuranF.pL K O F (m + 2) (K' + 2)) (K.mul t t)))))
    (K.mul (K.add (K.mul (cN K (m + 2)) (K.mul (K.mul (pwR K t m) t) (ev K (WilsonTuranF.pL K O F (m + 1) (K' + 2)) (K.mul t t))))
        (K.mul (cN K (m + 4)) (K.mul (K.mul (K.mul (K.mul (pwR K t m) t) t) t) (ev K (WilsonTuranF.pL K O F (m + 3) (K' + 2)) (K.mul t t)))))
      (K.mul (cN K (m + 2)) (K.mul (K.mul (pwR K t m) t) (ev K (WilsonTuranF.pL K O F (m + 1) (K' + 2)) (K.mul t t)))))
  have pn := AreaLower.pw_nn K O t ht0 h1 m
  generalize pwR K t m = p at *
  generalize ev K (WilsonTuranF.pL K O F m (K' + 2)) (K.mul t t) = e0 at *
  generalize ev K (WilsonTuranF.pL K O F (m + 1) (K' + 2)) (K.mul t t) = e1 at *
  generalize ev K (WilsonTuranF.pL K O F (m + 2) (K' + 2)) (K.mul t t) = e2 at *
  generalize ev K (WilsonTuranF.pL K O F (m + 3) (K' + 2)) (K.mul t t) = e3 at *
  have w := WilsonTailV.lmul K O (K.mul (K.mul p p) (K.mul t t)) _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ pn pn)
    (O.mul_nonneg _ _ ht0 ht0)) v
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ w (TripleE.le_of_eq' K O _ _ ?_))
  · lib_ring
  · lib_ring

/-- **base condition for the truncated Wilson coefficients** -/
theorem cs_base (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht0 : O.le K.zero t) (K' : Nat)
    (htail : O.le (sumN K (fun i => K.mul (K.mul (cN K (2 ^ ((i + K' + 2) + (i + K' + 2))))
        (F.inv (cN K (fact (i + K' + 1) * fact (i + K' + 1))))) (pwR K (K.mul t t) (i + K' + 2))) (K' + 3)) K.one) :
    O.le (K.mul (cS K O F t 1 (K' + 2)) (cS K O F t 1 (K' + 2)))
      (K.mul (K.add (cS K O F t 0 (K' + 2)) (cS K O F t 2 (K' + 2))) (cS K O F t 0 (K' + 2))) := by
  have v := WilsonBaseT.base_poly K O F h1 h10 K' (K.mul t t) (O.mul_nonneg _ _ ht0 ht0) htail
  rw [SU2Wilson2D.ev_mulL, SU2Wilson2D.ev_mulL, SU2Wilson2D.ev_mulL] at v
  rw [WilsonTuranF.cS_eq K O F h1 h10 t 1, WilsonTuranF.cS_eq K O F h1 h10 t 0, WilsonTuranF.cS_eq K O F h1 h10 t 2]
  unfold WilsonTuranF.A
  show O.le (K.mul (K.mul (cN K 2) (K.mul (K.mul K.one t) (ev K (WilsonTuranF.pL K O F 1 (K' + 2)) (K.mul t t))))
        (K.mul (cN K 2) (K.mul (K.mul K.one t) (ev K (WilsonTuranF.pL K O F 1 (K' + 2)) (K.mul t t)))))
    (K.mul (K.add (K.mul (cN K 1) (K.mul K.one (ev K (WilsonTuranF.pL K O F 0 (K' + 2)) (K.mul t t))))
        (K.mul (cN K 3) (K.mul (K.mul (K.mul K.one t) t) (ev K (WilsonTuranF.pL K O F 2 (K' + 2)) (K.mul t t)))))
      (K.mul (cN K 1) (K.mul K.one (ev K (WilsonTuranF.pL K O F 0 (K' + 2)) (K.mul t t)))))
  rw [show cN K 1 = K.one by unfold cN; lib_ring]
  have c4 : cN K 4 = K.mul (cN K 2) (cN K 2) := by rw [← cN_mul K]
  rw [c4] at v
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ v (TripleE.le_of_eq' K O _ _ ?_))
  · lib_ring
  · lib_ring

/-- **strong VV for the truncated Wilson coefficients at large index** -/
theorem cs_strong (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht0 : O.le K.zero t) (Y m Kk : Nat)
    (hK : 1 ≤ Kk) (hyY : O.le (K.mul t t) (cN K Y)) (hY2 : 2 * Y ≤ m + 4) (hY4 : 4 * Y ≤ m + 2) :
    O.le (K.mul (K.add (cS K O F t m Kk) (cS K O F t (m + 2) Kk)) (cS K O F t (m + 2) Kk))
      (K.mul (cS K O F t (m + 1) Kk) (cS K O F t (m + 1) Kk)) := by
  have v := WilsonStrong.strong_vv K O F h1 h10 Y m Kk hK (K.mul t t) (O.mul_nonneg _ _ ht0 ht0) hyY hY2 hY4
  rw [SU2Wilson2D.ev_mulL, SU2Wilson2D.ev_mulL, SU2Wilson2D.ev_mulL,
    cN_mul K (m + 1), cN_mul K (m + 3), cN_mul K (m + 2) (m + 2)] at v
  rw [WilsonTuranF.cS_eq K O F h1 h10 t m, WilsonTuranF.cS_eq K O F h1 h10 t (m + 2),
    WilsonTuranF.cS_eq K O F h1 h10 t (m + 1)]
  unfold WilsonTuranF.A
  show O.le (K.mul (K.add (K.mul (cN K (m + 1)) (K.mul (pwR K t m) (ev K (WilsonTuranF.pL K O F m Kk) (K.mul t t))))
        (K.mul (cN K (m + 3)) (K.mul (K.mul (K.mul (pwR K t m) t) t) (ev K (WilsonTuranF.pL K O F (m + 2) Kk) (K.mul t t)))))
      (K.mul (cN K (m + 3)) (K.mul (K.mul (K.mul (pwR K t m) t) t) (ev K (WilsonTuranF.pL K O F (m + 2) Kk) (K.mul t t)))))
    (K.mul (K.mul (cN K (m + 2)) (K.mul (K.mul (pwR K t m) t) (ev K (WilsonTuranF.pL K O F (m + 1) Kk) (K.mul t t))))
      (K.mul (cN K (m + 2)) (K.mul (K.mul (pwR K t m) t) (ev K (WilsonTuranF.pL K O F (m + 1) Kk) (K.mul t t)))))
  have pn := AreaLower.pw_nn K O t ht0 h1 m
  generalize pwR K t m = p at *
  generalize ev K (WilsonTuranF.pL K O F m Kk) (K.mul t t) = e0 at *
  generalize ev K (WilsonTuranF.pL K O F (m + 1) Kk) (K.mul t t) = e1 at *
  generalize ev K (WilsonTuranF.pL K O F (m + 2) Kk) (K.mul t t) = e2 at *
  have w := WilsonTailV.lmul K O (K.mul (K.mul p p) (K.mul t t)) _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ pn pn)
    (O.mul_nonneg _ _ ht0 ht0)) v
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ w (TripleE.le_of_eq' K O _ _ ?_))
  · lib_ring
  · lib_ring

/-- scaling an inequality of products by i·i ≥ 0 -/
theorem scale2 (a b c d i : R) (hi : O.le K.zero i) (h : O.le (K.mul a b) (K.mul c d)) :
    O.le (K.mul (K.mul a i) (K.mul b i)) (K.mul (K.mul c i) (K.mul d i)) := by
  have w := O.mul_le_mul_right _ _ (K.mul i i) h (O.mul_nonneg _ _ hi hi)
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ w (TripleE.le_of_eq' K O _ _ ?_)) <;> lib_ring

/-- **the normalised truncated Wilson weight wl(t, K'+1, L) is v-good for t² ≤ Y**, given the tail condition at
  truncation K' + 2 and a length L with 3 ≤ L, 2Y ≤ L + 1, 4Y + 1 ≤ L -/
theorem wl_good_big (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht0 : O.le K.zero t) (htne : t ≠ K.zero)
    (Y K' L : Nat) (hyY : O.le (K.mul t t) (cN K Y))
    (htail : O.le (sumN K (fun i => K.mul (K.mul (cN K (2 ^ ((i + K' + 2) + (i + K' + 2))))
        (F.inv (cN K (fact (i + K' + 1) * fact (i + K' + 1))))) (pwR K (K.mul t t) (i + K' + 2))) (K' + 3)) K.one)
    (hL3 : 3 ≤ L) (hY2 : 2 * Y ≤ L + 1) (hY4 : 4 * Y + 1 ≤ L) :
    L1Full.Good K O (WilsonCone.wl K O F t (K' + 1) L) := by
  have c0 := WilsonGood.cS_nn K O F h1 h10 t ht0 0 (K' + 2)
  have c0ne := WilsonGood.c_ne K O F h1 h10 t ht0 htne 0 (K' + 1)
  have i0 := F.inv_pos _ c0 c0ne
  have co_in : ∀ n, n < L → co K (WilsonCone.wl K O F t (K' + 1) L) n
      = K.mul (cS K O F t n (K' + 2)) (F.inv (cS K O F t 0 (K' + 2))) := fun n hn => by
    unfold WilsonCone.wl
    rw [RatioStep.co_lmap K _ L 0 n hn, Nat.zero_add]
  have co_out : ∀ n, L ≤ n → co K (WilsonCone.wl K O F t (K' + 1) L) n = K.zero := fun n hn => by
    unfold WilsonCone.wl
    exact RatioStep.co_lmap_ge K _ L 0 n hn
  have gnn : ∀ n, O.le K.zero (K.mul (cS K O F t n (K' + 2)) (F.inv (cS K O F t 0 (K' + 2)))) := fun n =>
    O.mul_nonneg _ _ (WilsonGood.cS_nn K O F h1 h10 t ht0 n (K' + 2)) i0
  have Znn : ∀ n, O.le K.zero (co K (WilsonCone.wl K O F t (K' + 1) L) n) := fun n => by
    cases Nat.lt_or_ge n L with
    | inl h => rw [co_in n h]; exact gnn n
    | inr h => rw [co_out n h]; exact O.le_refl _
  refine ⟨Znn, fun j hj => ?_, fun m => ?_, ?_⟩
  · have hjL : j < L := by
      have := hj; unfold WilsonCone.wl at this; rw [WilsonGood.len_lmap] at this; exact this
    rw [co_in j hjL]
    exact FlowStep.mul_ne K O F h10 _ _ (WilsonGood.c_ne K O F h1 h10 t ht0 htne j (K' + 1)) (OField.inv_ne K O F _ c0ne h10)
  · unfold HalfRatio.VV
    cases Nat.lt_or_ge (m + 2) L with
    | inr h =>
      rw [co_out (m + 2) h, show K.mul (K.add (co K (WilsonCone.wl K O F t (K' + 1) L) m) K.zero) K.zero = K.zero by lib_ring]
      exact O.mul_nonneg _ _ (TopLC.add_nn K O _ _ (Znn _) (Znn _)) (Znn _)
    | inl h =>
      have h1L : m + 1 < L := Nat.lt_of_le_of_lt (Nat.le_succ (m + 1)) h
      have h0L : m < L := Nat.lt_of_le_of_lt (Nat.le_succ m) h1L
      cases Nat.lt_or_ge (m + 3) L with
      | inl h3 =>
        rw [co_in m h0L, co_in (m + 1) h1L, co_in (m + 2) h, co_in (m + 3) h3]
        have v := WilsonGoodT.cs_vv K O F h1 h10 t ht0 m K' htail
        have w := scale2 K O _ _ _ _ _ i0 v
        refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ w (TripleE.le_of_eq' K O _ _ ?_)) <;> lib_ring
      | inr h3 =>
        rw [co_in m h0L, co_in (m + 1) h1L, co_in (m + 2) h, co_out (m + 3) h3]
        have hm2 : 2 * Y ≤ m + 4 := Nat.le_trans hY2 (Nat.succ_le_succ h3)
        have hm4 : 4 * Y ≤ m + 2 := by
          have := Nat.le_trans hY4 h3
          exact Nat.le_of_succ_le_succ this
        have v := WilsonGoodT.cs_strong K O F h1 h10 t ht0 Y m (K' + 2) (Nat.succ_le_succ (Nat.zero_le _)) hyY hm2 hm4
        have w := scale2 K O _ _ _ _ _ i0 v
        refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ w (TripleE.le_of_eq' K O _ _ ?_)) <;> lib_ring
  · have h2 : 2 < L := hL3
    rw [co_in 1 (Nat.lt_trans (Nat.lt_succ_self 1) h2), co_in 0 (Nat.lt_trans (Nat.zero_lt_succ 1) h2), co_in 2 h2]
    have v := cs_base K O F h1 h10 t ht0 K' htail
    have w := scale2 K O _ _ _ _ _ i0 v
    refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ w (TripleE.le_of_eq' K O _ _ ?_)) <;> lib_ring

end WilsonGoodT

#print axioms WilsonGoodT.cs_vv
#print axioms WilsonGoodT.cs_base
#print axioms WilsonGoodT.cs_strong
#print axioms WilsonGoodT.scale2
#print axioms WilsonGoodT.wl_good_big
