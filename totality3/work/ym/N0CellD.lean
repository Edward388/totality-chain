/-
  ym/N0CellD — T45, G78m 6f-A′-1d (core2 cells): a Nat check on a cell p ≤ Qx ≤ p′ gives the n = 0 pair sum ≥ 0
  for every truncation from J on.
    fin         the scalar step: Q²v + p² ≤ Q², η·ed ≤ en, rhsP ≤ QE·Q²·RHS and the Nat inequality
                (7Q²·ed + 177·en·Q²)·QE ≤ rhsP·ed + p²·ed·QE  ⇒  6 + v + 177η ≤ RHS
    cellC       the Bool check of one cell (N = 2J+1, k_j = min(Q / (j(Q−p)), N))
    cell_core2  cellC ⇒ N0Core.core2P x N
    tail_all    (J+2) x^{4J+3} ≤ J+1 and 0 ≤ sumT x J ⇒ ∀ d, 0 ≤ sumT x (J + d)
    cell_sum    cellC and the tail test ⇒ ∀ d, 0 ≤ sumT x (J + d)
  Lean 4 core only, no axioms.
-/
import ym.N0CellC
import ym.PairCells
import ym.N0Band

namespace N0CellD

open YMChain LinkIntegral SU2Char ThetaBound3

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem one_le_cN (h1 : O.le K.zero K.one) (n : Nat) (h : 1 ≤ n) : O.le K.one (cN K n) := by
  have := SU2CharExp.cN_mono K O h1 1 n h
  rw [SU2CharExp.cN_one K] at this; exact this

theorem ne_of_one_le (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (a : R) (h : O.le K.one a) : a ≠ K.zero := by
  intro e; rw [e] at h; exact h10 (O.le_antisymm _ _ h h1)

/-- the scalar step -/
theorem fin (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q p ed en QE rhsP : Nat) (v η RHS : R)
    (hQ : 1 ≤ Q) (hed : 1 ≤ ed) (hQE : 1 ≤ QE)
    (hs1 : O.le (K.add (K.mul (cN K (Q * Q)) v) (cN K (p * p))) (cN K (Q * Q)))
    (hs2 : O.le (K.mul η (cN K ed)) (cN K en))
    (hs4 : O.le (cN K rhsP) (K.mul (K.mul (cN K QE) (cN K (Q * Q))) RHS))
    (hc : (7 * Q * Q * ed + 177 * en * Q * Q) * QE ≤ rhsP * ed + p * p * ed * QE) :
    O.le (K.add (K.add (cN K 6) v) (K.mul (cN K 177) η)) RHS := by
  have nn := SU2CharExp.cN_nn K O h1
  have cQ := one_le_cN K O h1 Q hQ
  have cQQ := N0CellC.one_le_mul K O _ _ h1 cQ cQ
  have ce := one_le_cN K O h1 ed hed
  have cE := one_le_cN K O h1 QE hQE
  have cC := N0CellC.one_le_mul K O _ _ h1 (N0CellC.one_le_mul K O _ _ h1 ce cE) cQQ
  apply O.pos_cancel _ _ _ (O.le_trans _ _ _ h1 cC) (ne_of_one_le K O h1 h10 _ cC)
  have a1 := O.mul_le_mul_right _ _ _ hs1 (O.mul_nonneg _ _ (nn ed) (nn QE))
  have a2 := O.mul_le_mul_right _ _ _ hs2 (O.mul_nonneg _ _ (nn 177) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (nn Q) (nn Q)) (nn QE)))
  have a3 := SU2CharExp.cN_mono K O h1 _ _ hc
  have a4 := O.mul_le_mul_right _ _ _ hs4 (nn ed)
  have s1 := O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ (O.le_refl (K.mul (K.mul (cN K 6) (K.mul (cN K Q) (cN K Q))) (K.mul (cN K ed) (cN K QE)))) a1) a2
  have s2 := O.add_le_add _ _ _ _ a4 (O.le_refl (K.mul (cN K (p * p)) (K.mul (cN K ed) (cN K QE))))
  -- (6+v+177η)C + p²·ed·QE ≤ RHS·C + p²·ed·QE
  have big : O.le (K.add (K.mul (K.add (K.add (cN K 6) v) (K.mul (cN K 177) η)) (K.mul (K.mul (cN K ed) (cN K QE)) (cN K (Q * Q))))
      (K.mul (cN K (p * p)) (K.mul (cN K ed) (cN K QE))))
      (K.add (K.mul RHS (K.mul (K.mul (cN K ed) (cN K QE)) (cN K (Q * Q)))) (K.mul (cN K (p * p)) (K.mul (cN K ed) (cN K QE)))) := by
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s1 (O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_)
      (O.le_trans _ _ _ a3 (O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s2 (N0Close.le_eq K O _ _ ?_))))))
    · rw [SU2CharExp.cN_mul K Q Q]
      generalize cN K Q = q; generalize cN K ed = e; generalize cN K QE = E; generalize cN K (p * p) = pp
      generalize cN K 6 = c6; generalize cN K 177 = c7; lib_ring
    · repeat (first | rw [SU2CharExp.cN_mul K] | rw [SU2Char.cN_add K])
      generalize cN K Q = q; generalize cN K ed = e; generalize cN K QE = E; generalize cN K p = pv
      generalize cN K en = n; unfold SU2Char.cN; lib_ring
    · repeat (first | rw [SU2CharExp.cN_mul K] | rw [SU2Char.cN_add K])
      generalize cN K ed = e; generalize cN K QE = E; generalize cN K p = pv; generalize cN K rhsP = r; lib_ring
    · rw [SU2CharExp.cN_mul K Q Q]
      generalize cN K Q = q; generalize cN K ed = e; generalize cN K QE = E; generalize cN K (p * p) = pp; lib_ring
  have := O.add_le_add _ _ _ _ big (O.le_refl (K.neg (K.mul (cN K (p * p)) (K.mul (cN K ed) (cN K QE)))))
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ this (N0Close.le_eq K O _ _ ?_))
  · rw [SU2CharExp.cN_mul K Q Q]; generalize K.mul (cN K (p * p)) (K.mul (cN K ed) (cN K QE)) = X; lib_ring
  · rw [SU2CharExp.cN_mul K Q Q]; generalize K.mul (cN K (p * p)) (K.mul (cN K ed) (cN K QE)) = X; lib_ring

/-- truncation index of the ϑ₃ lower bound -/
def kof (Q a N : Nat) : Nat := Nat.min (Q / a) N

def edN (Q pp N : Nat) : Nat := (Q + (N + 1) * (Q - pp)) ^ (N + 1)
def enN (Q N : Nat) : Nat := N0CellC.cE N * Q ^ (N + 1)
def QEN (Q k1 k4 k8 : Nat) : Nat := Q ^ k1 * (Q ^ k4 * Q ^ k4) * ((Q ^ k8 * Q ^ k8) * (Q ^ k8 * Q ^ k8)) * Q ^ 5
def rhsN (Q p pp N k1 k4 k8 : Nat) : Nat :=
  N0CellA.th3Q Q (Q - p) k1 * (N0CellA.th3Q Q (4 * (Q - p)) k4 * N0CellA.th3Q Q (4 * (Q - p)) k4) *
    ((N0CellA.th3Q Q (8 * (Q - p)) k8 * N0CellA.th3Q Q (8 * (Q - p)) k8) * (N0CellA.th3Q Q (8 * (Q - p)) k8 * N0CellA.th3Q Q (8 * (Q - p)) k8)) *
    N0CellB.WQs Q p pp N * ((Q - pp) * (Q + p))

/-- the Nat facts of one cell, with explicit k's -/
def cellK (Q p pp N k1 k4 k8 : Nat) : Bool :=
  Nat.ble 1 Q && Nat.ble p Q && Nat.ble (pp + 1) Q && Nat.ble (k1 * (Q - p)) Q && Nat.ble (k4 * (4 * (Q - p))) Q &&
  Nat.ble (k8 * (8 * (Q - p))) Q && Nat.ble k1 N && Nat.ble k4 N && Nat.ble k8 N &&
  Nat.ble (enN Q N) (edN Q pp N) &&
  Nat.ble ((7 * Q * Q * edN Q pp N + 177 * enN Q N * Q * Q) * QEN Q k1 k4 k8)
    (rhsN Q p pp N k1 k4 k8 * edN Q pp N + p * p * edN Q pp N * QEN Q k1 k4 k8)

/-- one cell at truncation N = 2J + 1 -/
def cellC (Q p pp J : Nat) : Bool :=
  cellK Q p pp (2 * J + 1) (kof Q (Q - p) (2 * J + 1)) (kof Q (4 * (Q - p)) (2 * J + 1)) (kof Q (8 * (Q - p)) (2 * J + 1))

theorem ble_le {a b : Nat} (h : Nat.ble a b = true) : a ≤ b := Nat.le_of_ble_eq_true h

theorem pos_pow (Q : Nat) (hQ : 1 ≤ Q) : ∀ n, 1 ≤ Q ^ n
  | 0 => Nat.le_refl 1
  | n + 1 => by
    show 1 ≤ Q ^ n * Q
    exact Nat.mul_le_mul (pos_pow Q hQ n) hQ

theorem one_le_mulN (a b : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b) : 1 ≤ a * b :=
  Nat.mul_le_mul ha hb

theorem th3_mono_le (h1 : O.le K.zero K.one) (y : R) (hy0 : O.le K.zero y) (Q a k N : Nat) (h10 : K.one ≠ K.zero)
    (hy1 : O.le y K.one) (hQ : 1 ≤ Q) (ha : O.le (K.mul (cN K Q) (K.add K.one (K.neg y))) (cN K a))
    (hk : k * a ≤ Q) (hkN : k ≤ N) :
    O.le (cN K (N0CellA.th3Q Q a k)) (K.mul (cN K (Q ^ k)) (th3 K y N)) := by
  have := N0CellA.th3Q_le K O h1 h10 y hy0 hy1 Q a k (N - k) hQ ha hk
  rw [LibNatSub.add_sub_of_le hkN] at this; exact this

/-- **one cell ⇒ core2** -/
theorem cell_core2 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (hx0 : O.le K.zero x) (hx1 : O.le x K.one)
    (Q p pp N k1 k4 k8 : Nat) (hl : O.le (cN K p) (K.mul (cN K Q) x)) (hu : O.le (K.mul (cN K Q) x) (cN K pp))
    (hc : cellK Q p pp N k1 k4 k8 = true) : N0Core.core2P K O x N := by
  have hmain := ble_le (PairCells.band_r _ _ hc)
  have c1 := PairCells.band_l _ _ hc
  have hη := ble_le (PairCells.band_r _ _ c1)
  have c2 := PairCells.band_l _ _ c1
  have hk8N := ble_le (PairCells.band_r _ _ c2)
  have c3 := PairCells.band_l _ _ c2
  have hk4N := ble_le (PairCells.band_r _ _ c3)
  have c4 := PairCells.band_l _ _ c3
  have hk1N := ble_le (PairCells.band_r _ _ c4)
  have c5 := PairCells.band_l _ _ c4
  have hk8 := ble_le (PairCells.band_r _ _ c5)
  have c6 := PairCells.band_l _ _ c5
  have hk4 := ble_le (PairCells.band_r _ _ c6)
  have c7 := PairCells.band_l _ _ c6
  have hk1 := ble_le (PairCells.band_r _ _ c7)
  have c8 := PairCells.band_l _ _ c7
  have hpp1 := ble_le (PairCells.band_r _ _ c8)
  have c9 := PairCells.band_l _ _ c8
  have hp := ble_le (PairCells.band_r _ _ c9)
  have hQ := ble_le (PairCells.band_l _ _ c9)
  have hpp : pp ≤ Q := Nat.le_trans (Nat.le_succ pp) hpp1
  have nn := SU2CharExp.cN_nn K O h1
  have q2 := sq_unit K O x hx0 hx1
  have q4 := sq_unit K O _ q2.1 q2.2
  have q8 := sq_unit K O _ q4.1 q4.2
  have g1 := N0CellB.gap_up K O x Q p hp hl
  have g2 := N0CellB.gap_low K O x Q pp hpp hu
  -- ϑ₃ lower bounds
  have A1 := th3_mono_le K O h1 x hx0 Q (Q - p) k1 N h10 hx1 hQ g1 hk1 hk1N
  have g4 : O.le (K.mul (cN K Q) (K.add K.one (K.neg (K.mul (K.mul x x) (K.mul x x))))) (cN K (4 * (Q - p))) := by
    have m := N0CellC.mul_le_l K O _ _ _ (nn Q) (N0Band.gap4 K O x hx0 hx1)
    have m2 := N0CellC.mul_le_l K O _ _ _ (nn 4) g1
    rw [SU2CharExp.cN_mul K]
    exact O.le_trans _ _ _ m (O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by
      generalize cN K Q = q; generalize cN K 4 = c; lib_ring)) m2)
  have g8 : O.le (K.mul (cN K Q) (K.add K.one (K.neg (K.mul (K.mul (K.mul x x) (K.mul x x)) (K.mul (K.mul x x) (K.mul x x)))))) (cN K (8 * (Q - p))) := by
    have m := N0CellC.mul_le_l K O _ _ _ (nn Q) (N0Band.gap8 K O x hx0 hx1)
    have m2 := N0CellC.mul_le_l K O _ _ _ (nn 8) g1
    rw [SU2CharExp.cN_mul K]
    exact O.le_trans _ _ _ m (O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by
      generalize cN K Q = q; generalize cN K 8 = c; lib_ring)) m2)
  have A4 := th3_mono_le K O h1 _ q4.1 Q (4 * (Q - p)) k4 N h10 q4.2 hQ g4 hk4 hk4N
  have A8 := th3_mono_le K O h1 _ q8.1 Q (8 * (Q - p)) k8 N h10 q8.2 hQ g8 hk8 hk8N
  have AW := N0CellB.WQs_le K O h1 x hx0 hx1 Q p pp N 0 hp hpp hl hu
  rw [Nat.add_zero] at AW
  -- v bounds
  have hQp : O.le (cN K (Q + p)) (K.mul (cN K Q) (K.add K.one x)) := by
    have := O.add_le_add _ _ _ _ (O.le_refl (cN K Q)) hl
    rw [SU2Char.cN_add K]
    exact O.le_trans _ _ _ this (N0Close.le_eq K O _ _ (by generalize cN K Q = q; lib_ring))
  have Av : O.le (cN K ((Q - pp) * (Q + p))) (K.mul (cN K (Q * Q)) (K.add K.one (K.neg (K.mul x x)))) := by
    have m := N0Core.mul_le2 K O _ _ _ _ (nn _) (nn _) g2 hQp
    rw [SU2CharExp.cN_mul K, SU2CharExp.cN_mul K Q Q]
    exact O.le_trans _ _ _ m (N0Close.le_eq K O _ _ (by generalize cN K Q = q; lib_ring))
  have hs1 : O.le (K.add (K.mul (cN K (Q * Q)) (K.add K.one (K.neg (K.mul x x)))) (cN K (p * p))) (cN K (Q * Q)) := by
    have m := N0Core.mul_le2 K O _ _ _ _ (nn p) (nn p) hl hl
    have := O.add_le_add _ _ _ _ (O.le_refl (K.mul (cN K (Q * Q)) (K.add K.one (K.neg (K.mul x x))))) m
    rw [SU2CharExp.cN_mul K p p]
    refine O.le_trans _ _ _ this (N0Close.le_eq K O _ _ ?_)
    rw [SU2CharExp.cN_mul K Q Q]; generalize cN K Q = q; lib_ring
  -- η
  have gq := N0CellB.gQ K O h1 x hx0 hx1 Q pp (N + 1) hpp hu
  have hs2 : O.le (K.mul (K.mul (cN K (N0CellC.cE N)) (pwR K x ((N + 1) * (N + 1)))) (cN K (edN Q pp N))) (cN K (enN Q N)) := by
    have m := N0CellC.mul_le_l K O _ _ _ (nn (N0CellC.cE N)) gq
    show O.le (K.mul (K.mul (cN K (N0CellC.cE N)) (pwR K x ((N + 1) * (N + 1)))) (cN K ((Q + (N + 1) * (Q - pp)) ^ (N + 1))))
      (cN K (N0CellC.cE N * Q ^ (N + 1)))
    rw [SU2CharExp.cN_mul K (N0CellC.cE N)]
    exact O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by
      show _ = K.mul (cN K (N0CellC.cE N)) (K.mul (pwR K x ((N + 1) * (N + 1))) (cN K ((Q + (N + 1) * (Q - pp)) ^ (N + 1))))
      generalize cN K (N0CellC.cE N) = c; generalize pwR K x ((N + 1) * (N + 1)) = G
      generalize cN K ((Q + (N + 1) * (Q - pp)) ^ (N + 1)) = e; lib_ring)) m
  have hed : 1 ≤ edN Q pp N := pos_pow _ (Nat.le_trans hQ (Nat.le_add_right Q _)) _
  have hη1 : O.le (K.mul (cN K (N0CellC.cE N)) (pwR K x ((N + 1) * (N + 1)))) K.one := by
    have ce := one_le_cN K O h1 _ hed
    apply O.pos_cancel _ _ _ (O.le_trans _ _ _ h1 ce) (ne_of_one_le K O h1 h10 _ ce)
    exact O.le_trans _ _ _ hs2 (O.le_trans _ _ _ (SU2CharExp.cN_mono K O h1 _ _ hη)
      (N0Close.le_eq K O _ _ (by generalize cN K (edN Q pp N) = e; lib_ring)))
  -- rhsP ≤ QE·Q²·RHS
  have P4 := N0Core.mul_le2 K O _ _ _ _ (nn _) (nn _) A4 A4
  have P8a := N0Core.mul_le2 K O _ _ _ _ (nn _) (nn _) A8 A8
  have P8 := N0Core.mul_le2 K O _ _ _ _ (O.mul_nonneg _ _ (nn _) (nn _)) (O.mul_nonneg _ _ (nn _) (nn _)) P8a P8a
  have P1 := N0Core.mul_le2 K O _ _ _ _ (nn _) (O.mul_nonneg _ _ (nn _) (nn _)) A1 P4
  have P2 := N0Core.mul_le2 K O _ _ _ _ (O.mul_nonneg _ _ (nn _) (O.mul_nonneg _ _ (nn _) (nn _)))
    (O.mul_nonneg _ _ (O.mul_nonneg _ _ (nn _) (nn _)) (O.mul_nonneg _ _ (nn _) (nn _))) P1 P8
  have P3 := N0Core.mul_le2 K O _ _ _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (nn _) (O.mul_nonneg _ _ (nn _) (nn _)))
    (O.mul_nonneg _ _ (O.mul_nonneg _ _ (nn _) (nn _)) (O.mul_nonneg _ _ (nn _) (nn _)))) (nn _) P2 AW
  have P5 := N0Core.mul_le2 K O _ _ _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (nn _) (O.mul_nonneg _ _ (nn _) (nn _)))
    (O.mul_nonneg _ _ (O.mul_nonneg _ _ (nn _) (nn _)) (O.mul_nonneg _ _ (nn _) (nn _)))) (nn _)) (nn _) P3 Av
  have hs4 : O.le (cN K (rhsN Q p pp N k1 k4 k8)) (K.mul (K.mul (cN K (QEN Q k1 k4 k8)) (cN K (Q * Q)))
      (K.mul (K.mul (th3 K x N) (K.mul (K.mul (th3 K (K.mul (K.mul x x) (K.mul x x)) N) (th3 K (K.mul (K.mul x x) (K.mul x x)) N)) (K.mul (K.mul (th3 K (K.mul (K.mul (K.mul x x) (K.mul x x)) (K.mul (K.mul x x) (K.mul x x))) N) (th3 K (K.mul (K.mul (K.mul x x) (K.mul x x)) (K.mul (K.mul x x) (K.mul x x))) N)) (K.mul (th3 K (K.mul (K.mul (K.mul x x) (K.mul x x)) (K.mul (K.mul x x) (K.mul x x))) N) (th3 K (K.mul (K.mul (K.mul x x) (K.mul x x)) (K.mul (K.mul x x) (K.mul x x))) N)))))
        (K.mul (GaussVar2.W K x N) (K.add K.one (K.neg (K.mul x x)))))) := by
    show O.le (cN K (N0CellA.th3Q Q (Q - p) k1 * (N0CellA.th3Q Q (4 * (Q - p)) k4 * N0CellA.th3Q Q (4 * (Q - p)) k4) *
      ((N0CellA.th3Q Q (8 * (Q - p)) k8 * N0CellA.th3Q Q (8 * (Q - p)) k8) * (N0CellA.th3Q Q (8 * (Q - p)) k8 * N0CellA.th3Q Q (8 * (Q - p)) k8)) *
      N0CellB.WQs Q p pp N * ((Q - pp) * (Q + p)))) (K.mul (K.mul (cN K (Q ^ k1 * (Q ^ k4 * Q ^ k4) * ((Q ^ k8 * Q ^ k8) * (Q ^ k8 * Q ^ k8)) * Q ^ 5)) (cN K (Q * Q))) _)
    rw [SU2CharExp.cN_mul K _ ((Q - pp) * (Q + p)), SU2CharExp.cN_mul K _ (N0CellB.WQs Q p pp N),
      SU2CharExp.cN_mul K (N0CellA.th3Q Q (Q - p) k1 * _), SU2CharExp.cN_mul K (N0CellA.th3Q Q (Q - p) k1),
      SU2CharExp.cN_mul K (N0CellA.th3Q Q (4 * (Q - p)) k4), SU2CharExp.cN_mul K (N0CellA.th3Q Q (8 * (Q - p)) k8 * _),
      SU2CharExp.cN_mul K (N0CellA.th3Q Q (8 * (Q - p)) k8)]
    refine O.le_trans _ _ _ P5 (N0Close.le_eq K O _ _ ?_)
    rw [SU2CharExp.cN_mul K _ (Q ^ 5), SU2CharExp.cN_mul K _ ((Q ^ k8 * Q ^ k8) * (Q ^ k8 * Q ^ k8)),
      SU2CharExp.cN_mul K (Q ^ k1), SU2CharExp.cN_mul K (Q ^ k4), SU2CharExp.cN_mul K (Q ^ k8 * Q ^ k8),
      SU2CharExp.cN_mul K (Q ^ k8)]
    generalize cN K (Q ^ k1) = e1; generalize cN K (Q ^ k4) = e4; generalize cN K (Q ^ k8) = e8
    generalize cN K (Q ^ 5) = e5; generalize cN K (Q * Q) = qq
    generalize th3 K x N = a1; generalize th3 K (K.mul (K.mul x x) (K.mul x x)) N = a4
    generalize th3 K (K.mul (K.mul (K.mul x x) (K.mul x x)) (K.mul (K.mul x x) (K.mul x x))) N = a8
    generalize GaussVar2.W K x N = w; generalize K.add K.one (K.neg (K.mul x x)) = v; lib_ring
  have hQE : 1 ≤ QEN Q k1 k4 k8 :=
    one_le_mulN _ _ (one_le_mulN _ _ (one_le_mulN _ _ (pos_pow Q hQ k1) (one_le_mulN _ _ (pos_pow Q hQ k4) (pos_pow Q hQ k4)))
      (one_le_mulN _ _ (one_le_mulN _ _ (pos_pow Q hQ k8) (pos_pow Q hQ k8)) (one_le_mulN _ _ (pos_pow Q hQ k8) (pos_pow Q hQ k8))))
      (pos_pow Q hQ 5)
  apply N0CellC.core2_of K O h1 x hx0 hx1 N hη1
  exact fin K O h1 h10 Q p (edN Q pp N) (enN Q N) (QEN Q k1 k4 k8) (rhsN Q p pp N k1 k4 k8) _ _ _ hQ hed hQE hs1 hs2 hs4 hmain

end N0CellD

#print axioms N0CellD.one_le_cN
#print axioms N0CellD.fin
#print axioms N0CellD.ble_le
#print axioms N0CellD.pos_pow
#print axioms N0CellD.one_le_mulN
#print axioms N0CellD.th3_mono_le
#print axioms N0CellD.cell_core2
