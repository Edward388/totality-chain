/-
  ym/QdDom — T45, G56e-4b5 [T1] (R2a-7d): the domain facts of the (P') cover of 80w ≥ 64, q < 0.995 (w = q^{2S}, S = σ + 1):
      w_le    w ≤ q²
      wsq     sq·q ≤ qh  ⇒  sq²·(80w) ≤ 80·qh²
      wtop    sq·q ≤ qh, 80·qh² ≤ B·sq²  ⇒  80w ≤ B           (the top w-cell of a q-row)
      qlow    68 ≤ 80w  ⇒  92 ≤ 100q                          (80·92² < 68·100²)
      qlow64  64 ≤ 80w  ⇒  89 ≤ 100q                          (80·89² < 64·100²)
  Lean 4 core only, no axioms.
-/
import ym.R2a7Skip
import ym.ConeBound
import ym.B2Box
import ym.R2aPos
import ym.RingZ

namespace QdDom

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem w_le (h1 : O.le K.zero K.one) (q : R) (hq0 : O.le K.zero q) (hq1 : O.le q K.one) (σ : Nat) :
    O.le (pwR K q (2 * (σ + 1))) (K.mul q q) := by
  have t := ConeBound.pw_anti K O h1 q hq0 hq1 (2 * (σ + 1)) 2 (Nat.le_add_left 2 (2 * σ))
  refine O.le_trans _ _ _ t (N0Close.le_eq K O _ _ ?_)
  show K.mul (K.mul K.one q) q = K.mul q q
  lib_ring

theorem wsq (h1 : O.le K.zero K.one) (q : R) (hq0 : O.le K.zero q) (hq1 : O.le q K.one) (σ sq qh : Nat)
    (hb : O.le (K.mul (cN K sq) q) (K.mul (cN K qh) K.one)) :
    O.le (K.mul (cN K (sq * sq)) (K.mul (cN K 80) (pwR K q (2 * (σ + 1))))) (cN K (80 * (qh * qh))) := by
  have a := B2Box.sq_le K O _ _ (O.mul_nonneg _ _ (BDom.cnn K O h1 sq) hq0) hb
  have c := PolyMono.mul_le_left K O _ _ _ (BDom.cnn K O h1 80) a
  have wq := PolyMono.mul_le_left K O _ _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (BDom.cnn K O h1 sq) (BDom.cnn K O h1 sq)) (BDom.cnn K O h1 80))
    (w_le K O h1 q hq0 hq1 σ)
  rw [SU2CharExp.cN_mul K sq sq, SU2CharExp.cN_mul K 80 (qh * qh), SU2CharExp.cN_mul K qh qh]
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ wq (O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_)
    (O.le_trans _ _ _ c (N0Close.le_eq K O _ _ ?_))))
  · generalize pwR K q (2 * (σ + 1)) = w; generalize cN K sq = s; generalize cN K 80 = e; lib_ring
  · generalize cN K sq = s; generalize cN K 80 = e; lib_ring
  · generalize cN K qh = h; generalize cN K 80 = e; lib_ring

theorem wtop (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (q : R) (hq0 : O.le K.zero q) (hq1 : O.le q K.one) (σ s qh B : Nat)
    (hb : O.le (K.mul (cN K (s + 1)) q) (K.mul (cN K qh) K.one)) (hN : 80 * (qh * qh) ≤ B * ((s + 1) * (s + 1))) :
    O.le (K.mul (cN K 80) (pwR K q (2 * (σ + 1)))) (K.mul (cN K B) K.one) := by
  have t := O.le_trans _ _ _ (wsq K O h1 q hq0 hq1 σ (s + 1) qh hb) (SU2CharExp.cN_mono K O h1 _ _ hN)
  rw [SU2CharExp.cN_mul K B _] at t
  have P : YMChain.Pos K O (cN K ((s + 1) * (s + 1))) := by
    rw [SU2CharExp.cN_mul K (s + 1) (s + 1)]
    exact B2Box.pos_mul K O _ _ (R2aPos.cpos K O h1 h10 s) (R2aPos.cpos K O h1 h10 s)
  refine R2a7Skip.cancel K O _ _ _ P (O.le_trans _ _ _ t (N0Close.le_eq K O _ _ ?_))
  generalize cN K ((s + 1) * (s + 1)) = c; generalize cN K B = b; lib_ring

theorem qlow (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (q : R) (hq0 : O.le K.zero q) (hq1 : O.le q K.one) (σ : Nat)
    (a0 : O.le (K.mul (cN K 68) K.one) (K.mul (cN K 80) (pwR K q (2 * (σ + 1))))) :
    O.le (K.mul (cN K 92) K.one) (K.mul (cN K 100) q) := by
  cases O.le_total (K.mul (cN K 100) q) (K.mul (cN K 92) K.one) with
  | inr h => exact h
  | inl h =>
    have t := wsq K O h1 q hq0 hq1 σ 100 92 h
    have a := PolyMono.mul_le_left K O _ _ _ (BDom.cnn K O h1 (100 * 100)) a0
    have u := O.le_trans _ _ _ a t
    have e : K.mul (cN K (100 * 100)) (K.mul (cN K 68) K.one) = cN K 680000 := by
      rw [SU2CharExp.cN_mul K 100 100]
      unfold SU2Char.cN; ring_z
    rw [e] at u
    have u' : O.le (cN K (677120 + 1 + 2879)) (cN K 677120) := u
    exact (R2a7Skip.contra K O h1 h10 677120 2879 u').elim

theorem qlow64 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (q : R) (hq0 : O.le K.zero q) (hq1 : O.le q K.one) (σ : Nat)
    (a0 : O.le (K.mul (cN K 64) K.one) (K.mul (cN K 80) (pwR K q (2 * (σ + 1))))) :
    O.le (K.mul (cN K 89) K.one) (K.mul (cN K 100) q) := by
  cases O.le_total (K.mul (cN K 100) q) (K.mul (cN K 89) K.one) with
  | inr h => exact h
  | inl h =>
    have t := wsq K O h1 q hq0 hq1 σ 100 89 h
    have a := PolyMono.mul_le_left K O _ _ _ (BDom.cnn K O h1 (100 * 100)) a0
    have u := O.le_trans _ _ _ a t
    have e : K.mul (cN K (100 * 100)) (K.mul (cN K 64) K.one) = cN K 640000 := by
      rw [SU2CharExp.cN_mul K 100 100]
      unfold SU2Char.cN; ring_z
    rw [e] at u
    have u' : O.le (cN K (633680 + 1 + 6319)) (cN K 633680) := u
    exact (R2a7Skip.contra K O h1 h10 633680 6319 u').elim

end QdDom

#print axioms QdDom.w_le
#print axioms QdDom.wsq
#print axioms QdDom.wtop
#print axioms QdDom.qlow
#print axioms QdDom.qlow64
