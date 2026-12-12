/-
  ym/N0CellB — T45, G78m 6f-A′-1d (core2 cells): Nat-scaled bounds on a cell p ≤ Q x ≤ p′.
    gap_up      p ≤ Q, p ≤ Qx  ⇒  Q(1 − x) ≤ Q − p
    gap_low     p′ ≤ Q, Qx ≤ p′ ⇒  Q − p′ ≤ Q(1 − x)
    sub_le      Q(1 − y) ≤ a, c a ≤ Q  ⇒  Q − c a ≤ Q(1 − c(1 − y))
    oddSqN      Nat copy of GaussVar2.oddSq  (cN_oddSq)
    wterm       (M+1)·(Q−p′)(Q+p)·(Q−p′)²·(Q − (M²+2M)(Q−p))·oddSqN M ≤ Q⁵ · wl x M
    WQs, WQs_le Σ_{M' < M} of these ≤ Q⁵ · W x (M + n)
    gQ          x^{m²} (Q + m(Q − p′))^m ≤ Q^m          (N0Box.sq_decay)
  Lean 4 core only, no axioms.
-/
import ym.N0CellA
import ym.N0WLow
import ym.N0Box

namespace N0CellB

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem gap_up (x : R) (Q p : Nat) (hp : p ≤ Q) (hl : O.le (cN K p) (K.mul (cN K Q) x)) :
    O.le (K.mul (cN K Q) (K.add K.one (K.neg x))) (cN K (Q - p)) := by
  have e : cN K Q = K.add (cN K p) (cN K (Q - p)) := by rw [← SU2Char.cN_add K, LibNatSub.add_sub_of_le hp]
  have s := O.add_le_add _ _ _ _ hl (O.le_refl (K.add (cN K (Q - p)) (K.neg (K.mul (cN K Q) x))))
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s (N0Close.le_eq K O _ _ ?_))
  · rw [e]; generalize cN K p = P; generalize cN K (Q - p) = D; lib_ring
  · generalize cN K (Q - p) = D; generalize K.mul (cN K Q) x = X; lib_ring

theorem gap_low (x : R) (Q p : Nat) (hp : p ≤ Q) (hu : O.le (K.mul (cN K Q) x) (cN K p)) :
    O.le (cN K (Q - p)) (K.mul (cN K Q) (K.add K.one (K.neg x))) := by
  have e : cN K Q = K.add (cN K p) (cN K (Q - p)) := by rw [← SU2Char.cN_add K, LibNatSub.add_sub_of_le hp]
  have s := O.add_le_add _ _ _ _ hu (O.le_refl (K.add (cN K (Q - p)) (K.neg (K.mul (cN K Q) x))))
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s (N0Close.le_eq K O _ _ ?_))
  · generalize cN K (Q - p) = D; generalize K.mul (cN K Q) x = X; lib_ring
  · rw [e]; generalize cN K p = P; generalize cN K (Q - p) = D; lib_ring

theorem sub_le (h1 : O.le K.zero K.one) (y : R) (Q a c : Nat)
    (ha : O.le (K.mul (cN K Q) (K.add K.one (K.neg y))) (cN K a)) (hc : c * a ≤ Q) :
    O.le (cN K (Q - c * a)) (K.mul (cN K Q) (K.add K.one (K.neg (K.mul (cN K c) (K.add K.one (K.neg y)))))) := by
  have e : c * a + (Q - c * a) = Q := LibNatSub.add_sub_of_le hc
  have eQ : cN K Q = K.add (K.mul (cN K c) (cN K a)) (cN K (Q - c * a)) := by
    rw [← SU2CharExp.cN_mul K, ← SU2Char.cN_add K, e]
  have m := O.mul_le_mul_right _ _ _ ha (SU2CharExp.cN_nn K O h1 c)
  have s := O.add_le_add _ _ _ _ m (O.le_refl (K.add (cN K (Q - c * a)) (K.neg (K.mul (K.mul (cN K Q) (K.add K.one (K.neg y))) (cN K c)))))
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s (N0Close.le_eq K O _ _ ?_))
  · generalize cN K (Q - c * a) = r; generalize K.mul (K.mul (cN K Q) (K.add K.one (K.neg y))) (cN K c) = t; lib_ring
  · rw [eQ]; generalize cN K (Q - c * a) = r; generalize cN K c = C; generalize cN K a = A; lib_ring

/-- Nat copy of GaussVar2.oddSq -/
def oddSqN : Nat → Nat
  | 0 => 1
  | M + 1 => oddSqN M + (2 * M + 3) * (2 * M + 3)

theorem cN_oddSq : ∀ M, cN K (oddSqN M) = GaussVar2.oddSq K M
  | 0 => SU2CharExp.cN_one K
  | M + 1 => by
    show cN K (oddSqN M + (2 * M + 3) * (2 * M + 3)) = K.add (GaussVar2.oddSq K M) (K.mul (cN K (2 * M + 3)) (cN K (2 * M + 3)))
    rw [SU2Char.cN_add K, SU2CharExp.cN_mul K, cN_oddSq M]

/-- one slack term -/
theorem wterm (h1 : O.le K.zero K.one) (x : R) (hx0 : O.le K.zero x) (hx1 : O.le x K.one) (Q p pp M : Nat)
    (hp : p ≤ Q) (hpp : pp ≤ Q) (hl : O.le (cN K p) (K.mul (cN K Q) x)) (hu : O.le (K.mul (cN K Q) x) (cN K pp)) :
    O.le (cN K ((M + 1) * ((Q - pp) * (Q + p)) * ((Q - pp) * (Q - pp)) * (Q - (M * M + 2 * M) * (Q - p)) * oddSqN M))
      (K.mul (cN K (Q ^ 5)) (GaussVar2.wl K x M)) := by
  have hQ5 : O.le K.zero (cN K (Q ^ 5)) := SU2CharExp.cN_nn K O h1 _
  have hwl := N0WLow.wl_nn K O h1 x hx0 hx1 M
  cases Nat.le_total ((M * M + 2 * M) * (Q - p)) Q with
  | inr h =>
    rw [LibNatSub.sub_eq_zero h, Nat.mul_zero, Nat.zero_mul]
    exact O.mul_nonneg _ _ hQ5 hwl
  | inl h =>
    have nn := SU2CharExp.cN_nn K O h1
    have g1 := gap_up K O x Q p hp hl
    have g2 := gap_low K O x Q pp hpp hu
    have r := sub_le K O h1 x Q (Q - p) (M * M + 2 * M) g1 h
    -- (Q − p′)(Q + p) ≤ Q²(1 − x²)
    have hQp : O.le (cN K (Q + p)) (K.mul (cN K Q) (K.add K.one x)) := by
      have := O.add_le_add _ _ _ _ (O.le_refl (cN K Q)) hl
      rw [SU2Char.cN_add K]
      exact O.le_trans _ _ _ this (N0Close.le_eq K O _ _ (by generalize cN K Q = q; lib_ring))
    have a2 := N0Core.mul_le2 K O _ _ _ _ (nn _) (nn _) g2 hQp
    have a3 := N0Core.mul_le2 K O _ _ _ _ (nn _) (nn _) g2 g2
    have b1 := N0Core.mul_le2 K O _ _ _ _ (nn _) (O.mul_nonneg _ _ (nn _) (nn _)) (O.le_refl (cN K (M + 1))) a2
    have b2 := N0Core.mul_le2 K O _ _ _ _ (O.mul_nonneg _ _ (nn _) (O.mul_nonneg _ _ (nn _) (nn _)))
      (O.mul_nonneg _ _ (nn _) (nn _)) b1 a3
    have b3 := N0Core.mul_le2 K O _ _ _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (nn _) (O.mul_nonneg _ _ (nn _) (nn _)))
      (O.mul_nonneg _ _ (nn _) (nn _))) (nn _) b2 r
    have b4 := O.mul_le_mul_right _ _ _ b3 (GaussVar2.oddSq_nn K O h1 M)
    have wl := O.mul_le_mul_right _ _ _ (N0WLow.wl_low K O h1 x hx0 hx1 M) hQ5
    rw [SU2CharExp.cN_mul K _ (oddSqN M), SU2CharExp.cN_mul K _ (Q - (M * M + 2 * M) * (Q - p)),
      SU2CharExp.cN_mul K _ ((Q - pp) * (Q - pp)), SU2CharExp.cN_mul K (M + 1) ((Q - pp) * (Q + p)),
      SU2CharExp.cN_mul K (Q - pp) (Q + p), SU2CharExp.cN_mul K (Q - pp) (Q - pp), cN_oddSq K M]
    refine O.le_trans _ _ _ b4 (O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ wl (N0Close.le_eq K O _ _ (K.mul_comm _ _))))
    rw [PairCert.cN_pow K Q 5, show pwR K (cN K Q) 5 = K.mul (K.mul (K.mul (K.mul (K.mul K.one (cN K Q)) (cN K Q))
      (cN K Q)) (cN K Q)) (cN K Q) from rfl]
    generalize cN K Q = q; generalize cN K (M + 1) = m1; generalize GaussVar2.oddSq K M = o
    generalize cN K (M * M + 2 * M) = s; lib_ring

/-- the Nat slack sum -/
def WQs (Q p pp : Nat) : Nat → Nat
  | 0 => 0
  | M + 1 => WQs Q p pp M + (M + 1) * ((Q - pp) * (Q + p)) * ((Q - pp) * (Q - pp)) * (Q - (M * M + 2 * M) * (Q - p)) * oddSqN M

theorem WQs_le0 (h1 : O.le K.zero K.one) (x : R) (hx0 : O.le K.zero x) (hx1 : O.le x K.one) (Q p pp : Nat)
    (hp : p ≤ Q) (hpp : pp ≤ Q) (hl : O.le (cN K p) (K.mul (cN K Q) x)) (hu : O.le (K.mul (cN K Q) x) (cN K pp)) :
    ∀ M, O.le (cN K (WQs Q p pp M)) (K.mul (cN K (Q ^ 5)) (GaussVar2.W K x M))
  | 0 => by
    show O.le K.zero (K.mul (cN K (Q ^ 5)) K.zero)
    exact N0Close.le_eq K O _ _ (by generalize cN K (Q ^ 5) = c; lib_ring)
  | M + 1 => by
    have ih := WQs_le0 h1 x hx0 hx1 Q p pp hp hpp hl hu M
    have t := wterm K O h1 x hx0 hx1 Q p pp M hp hpp hl hu
    have s := O.add_le_add _ _ _ _ ih t
    show O.le (cN K (WQs Q p pp M + (M + 1) * ((Q - pp) * (Q + p)) * ((Q - pp) * (Q - pp)) * (Q - (M * M + 2 * M) * (Q - p)) * oddSqN M))
      (K.mul (cN K (Q ^ 5)) (K.add (GaussVar2.W K x M) (GaussVar2.wl K x M)))
    rw [SU2Char.cN_add K]
    exact O.le_trans _ _ _ s (N0Close.le_eq K O _ _ (by
      generalize cN K (Q ^ 5) = c; generalize GaussVar2.W K x M = w; generalize GaussVar2.wl K x M = l; lib_ring))

/-- **slack lower bound** at any truncation M + n -/
theorem WQs_le (h1 : O.le K.zero K.one) (x : R) (hx0 : O.le K.zero x) (hx1 : O.le x K.one) (Q p pp M n : Nat)
    (hp : p ≤ Q) (hpp : pp ≤ Q) (hl : O.le (cN K p) (K.mul (cN K Q) x)) (hu : O.le (K.mul (cN K Q) x) (cN K pp)) :
    O.le (cN K (WQs Q p pp M)) (K.mul (cN K (Q ^ 5)) (GaussVar2.W K x (M + n))) := by
  have a := WQs_le0 K O h1 x hx0 hx1 Q p pp hp hpp hl hu M
  have m := O.mul_le_mul_right _ _ _ (N0WLow.W_mono K O h1 x hx0 hx1 M n) (SU2CharExp.cN_nn K O h1 (Q ^ 5))
  exact O.le_trans _ _ _ a (O.le_trans _ _ _ (N0Close.le_eq K O _ _ (K.mul_comm _ _))
    (O.le_trans _ _ _ m (N0Close.le_eq K O _ _ (K.mul_comm _ _))))

/-- **Gaussian weight bound**: x^{m²} (Q + m(Q − p′))^m ≤ Q^m -/
theorem gQ (h1 : O.le K.zero K.one) (x : R) (hx0 : O.le K.zero x) (hx1 : O.le x K.one) (Q pp m : Nat)
    (hpp : pp ≤ Q) (hu : O.le (K.mul (cN K Q) x) (cN K pp)) :
    O.le (K.mul (pwR K x (m * m)) (cN K ((Q + m * (Q - pp)) ^ m))) (cN K (Q ^ m)) := by
  have g2 := gap_low K O x Q pp hpp hu
  have nn := SU2CharExp.cN_nn K O h1
  have hb : O.le (cN K (Q + m * (Q - pp))) (K.mul (cN K Q) (K.add K.one (K.mul (cN K m) (K.add K.one (K.neg x))))) := by
    have mm := O.mul_le_mul_right _ _ _ g2 (nn m)
    have := O.add_le_add _ _ _ _ (O.le_refl (cN K Q)) mm
    rw [SU2Char.cN_add K, SU2CharExp.cN_mul K]
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ this (N0Close.le_eq K O _ _ ?_))
    · generalize cN K Q = q; generalize cN K m = c; generalize cN K (Q - pp) = d; lib_ring
    · generalize cN K Q = q; generalize cN K m = c; lib_ring
  have p1 := AreaG.pw_base_mono K O h1 _ _ (nn _) hb m
  rw [N0CellA.pw_mul K] at p1
  have sd := N0Box.sq_decay K O h1 x hx0 hx1 m
  have hxm := ThetaDup5.pw_nn K O x hx0 h1 (m * m)
  have hQm : O.le K.zero (pwR K (cN K Q) m) := AreaLower.pw_nn K O _ (nn Q) h1 m
  have q1 := N0Core.mul_le2 K O _ _ _ _ hxm (AreaLower.pw_nn K O _ (nn _) h1 m) (O.le_refl _) p1
  have q2 := O.mul_le_mul_right _ _ _ sd hQm
  rw [PairCert.cN_pow K (Q + m * (Q - pp)), PairCert.cN_pow K Q]
  refine O.le_trans _ _ _ q1 (O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ q2 (N0Close.le_eq K O _ _ ?_)))
  · generalize pwR K x (m * m) = X; generalize pwR K (cN K Q) m = A
    generalize pwR K (K.add K.one (K.mul (cN K m) (K.add K.one (K.neg x)))) m = B; lib_ring
  · lib_ring

end N0CellB

#print axioms N0CellB.gap_up
#print axioms N0CellB.gap_low
#print axioms N0CellB.sub_le
#print axioms N0CellB.cN_oddSq
#print axioms N0CellB.wterm
#print axioms N0CellB.WQs_le0
#print axioms N0CellB.WQs_le
#print axioms N0CellB.gQ
