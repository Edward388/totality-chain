/-
  ym/DiagUp — T45, G66: (A) propagates up the diagonals.
  If X = x0 :: Y and Y.length ≤ t + 1, then c_{t+2+i}(X) = c_{t+i}(Y) (TopShift.cgc_top), so with
  D = (t+1)(t+3)c'_{t+1}² − (t+2)²c'_t c'_{t+2} ≥ 0 for Y and β = c'_t c'_{t+2} ≥ 0,
    (t+1)(t+3) · [(t+3)(t+5)c'_{t+1}² − (t+4)²β] = (t+1)(t+3)·D + (4t+12)(D + β) ≥ 0,
  i.e. (A) for Y at t gives (A) for X at t + 2. Iterating: (A) at n ≥ |X| − 1 follows from (A) on the boundary
  diagonal n = |Z| − 1 of the tails Z of X. Lean 4 core only, no axioms.
-/
import ym.TopShift
import ym.HeatL1All
import ym.AInd
import ym.BondLC3
import ym.TopLC

namespace DiagUp

open YMChain SU2Char HeatPair MigdalCone LinkIntegral

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- the statement (A) at index n -/
def Stmt (X : List R) (n : Nat) : Prop :=
  O.le (K.mul (LibRing.castN K ((n + 2) * (n + 2))) (K.mul (cgc K X X n) (cgc K X X (n + 2))))
    (K.mul (LibRing.castN K ((n + 1) * (n + 3))) (K.mul (cgc K X X (n + 1)) (cgc K X X (n + 1))))

/-- the ring identity behind the propagation step -/
theorem combine (c e w13 w2 w13' w2' A B : R)
    (hA : K.mul c w13' = K.add (K.mul c w13) (K.mul e w13))
    (hB : K.add (K.mul c w2') e = K.add (K.mul c w2) (K.mul e w2)) :
    LibRing.sub K (K.mul c (K.mul w13' A)) (K.mul c (K.mul w2' B))
      = K.add (K.mul c (LibRing.sub K (K.mul w13 A) (K.mul w2 B)))
          (K.mul e (K.add (LibRing.sub K (K.mul w13 A) (K.mul w2 B)) B)) := by
  have e1 : LibRing.sub K (K.mul c (K.mul w13' A)) (K.mul c (K.mul w2' B))
      = LibRing.sub K (K.mul (K.mul c w13') A) (K.mul (K.mul c w2') B) := by lib_ring
  have hB' : K.mul c w2' = LibRing.sub K (K.add (K.mul c w2) (K.mul e w2)) e := by
    rw [← hB]; lib_ring
  rw [e1, hA, hB']
  lib_ring

theorem step (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x0 : R) (Y : List R)
    (hg : L1Full.Good K O (x0 :: Y)) (L : Nat) (hY : Y.length = L + 1) (t : Nat) (hT : Y.length ≤ t + 1)
    (hA : Stmt K O Y t) : Stmt K O (x0 :: Y) (t + 2) := by
  have c0 : cgc K (x0 :: Y) (x0 :: Y) (t + 2) = cgc K Y Y t := TopShift.cgc_top K [x0] Y t hT
  have c1 : cgc K (x0 :: Y) (x0 :: Y) (t + 2 + 1) = cgc K Y Y (t + 1) :=
    TopShift.cgc_top K [x0] Y (t + 1) (Nat.le_succ_of_le hT)
  have c2 : cgc K (x0 :: Y) (x0 :: Y) (t + 2 + 2) = cgc K Y Y (t + 2) :=
    TopShift.cgc_top K [x0] Y (t + 2) (Nat.le_succ_of_le (Nat.le_succ_of_le hT))
  show O.le (K.mul (LibRing.castN K ((t + 2 + 2) * (t + 2 + 2))) (K.mul (cgc K (x0 :: Y) (x0 :: Y) (t + 2))
      (cgc K (x0 :: Y) (x0 :: Y) (t + 2 + 2))))
    (K.mul (LibRing.castN K ((t + 2 + 1) * (t + 2 + 3))) (K.mul (cgc K (x0 :: Y) (x0 :: Y) (t + 2 + 1))
      (cgc K (x0 :: Y) (x0 :: Y) (t + 2 + 1))))
  rw [c0, c1, c2]
  have hYg := AInd.good_tail K O x0 Y hg
  have hc : ∀ s, O.le K.zero (cgc K Y Y s) := fun s =>
    HeatL1All.cgc_nn K O Y Y L hY hYg.1 hYg.1 s
  have hB : O.le K.zero (K.mul (cgc K Y Y t) (cgc K Y Y (t + 2))) := O.mul_nonneg _ _ (hc t) (hc (t + 2))
  have hD : O.le K.zero (LibRing.sub K (K.mul (LibRing.castN K ((t + 1) * (t + 3))) (K.mul (cgc K Y Y (t + 1)) (cgc K Y Y (t + 1))))
      (K.mul (LibRing.castN K ((t + 2) * (t + 2))) (K.mul (cgc K Y Y t) (cgc K Y Y (t + 2))))) :=
    HeatV.sub_nn K O _ _ hA
  apply BondLC3.scale_cancel K O h1 h10 (t * t + 4 * t + 2)
  apply TopLC.le_of_sub_nn K O
  have nA : (t * t + 4 * t + 2 + 1) * ((t + 2 + 1) * (t + 2 + 3))
      = (t * t + 4 * t + 2 + 1) * ((t + 1) * (t + 3)) + (4 * t + 12) * ((t + 1) * (t + 3)) := by lib_nat
  have nB : (t * t + 4 * t + 2 + 1) * ((t + 2 + 2) * (t + 2 + 2)) + (4 * t + 12)
      = (t * t + 4 * t + 2 + 1) * ((t + 2) * (t + 2)) + (4 * t + 12) * ((t + 2) * (t + 2)) := by lib_nat
  have hAe : K.mul (LibRing.castN K (t * t + 4 * t + 2 + 1)) (LibRing.castN K ((t + 2 + 1) * (t + 2 + 3)))
      = K.add (K.mul (LibRing.castN K (t * t + 4 * t + 2 + 1)) (LibRing.castN K ((t + 1) * (t + 3))))
          (K.mul (LibRing.castN K (4 * t + 12)) (LibRing.castN K ((t + 1) * (t + 3)))) := by
    rw [← RingZ.castN_mul K (t * t + 4 * t + 2 + 1) ((t + 2 + 1) * (t + 2 + 3)),
      ← RingZ.castN_mul K (t * t + 4 * t + 2 + 1) ((t + 1) * (t + 3)),
      ← RingZ.castN_mul K (4 * t + 12) ((t + 1) * (t + 3)),
      ← RingZ.castN_add K ((t * t + 4 * t + 2 + 1) * ((t + 1) * (t + 3))) ((4 * t + 12) * ((t + 1) * (t + 3))), nA]
  have hBe : K.add (K.mul (LibRing.castN K (t * t + 4 * t + 2 + 1)) (LibRing.castN K ((t + 2 + 2) * (t + 2 + 2))))
        (LibRing.castN K (4 * t + 12))
      = K.add (K.mul (LibRing.castN K (t * t + 4 * t + 2 + 1)) (LibRing.castN K ((t + 2) * (t + 2))))
          (K.mul (LibRing.castN K (4 * t + 12)) (LibRing.castN K ((t + 2) * (t + 2)))) := by
    rw [← RingZ.castN_mul K (t * t + 4 * t + 2 + 1) ((t + 2 + 2) * (t + 2 + 2)),
      ← RingZ.castN_add K ((t * t + 4 * t + 2 + 1) * ((t + 2 + 2) * (t + 2 + 2))) (4 * t + 12),
      ← RingZ.castN_mul K (t * t + 4 * t + 2 + 1) ((t + 2) * (t + 2)),
      ← RingZ.castN_mul K (4 * t + 12) ((t + 2) * (t + 2)),
      ← RingZ.castN_add K ((t * t + 4 * t + 2 + 1) * ((t + 2) * (t + 2))) ((4 * t + 12) * ((t + 2) * (t + 2))), nB]
  rw [combine K _ _ _ _ _ _ _ _ hAe hBe]
  have hc0 : O.le K.zero (LibRing.castN K (t * t + 4 * t + 2 + 1)) := SU2CharExp.cN_nn K O h1 _
  have he : O.le K.zero (LibRing.castN K (4 * t + 12)) := SU2CharExp.cN_nn K O h1 _
  exact TopLC.add_nn K O _ _ (O.mul_nonneg _ _ hc0 hD) (O.mul_nonneg _ _ he (TopLC.add_nn K O _ _ hD hB))

/-- **propagation up the diagonals**: if (A) holds on the boundary diagonal n = |Z| − 1 for every v-good Z with
  |Z| ≤ M + 1, then (A) holds for every v-good X at every n ≥ |X| − 1 with 2|X| − n ≤ M + 2 -/
theorem diag_up (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (M : Nat)
    (base : ∀ (Z : List R) (L : Nat), L1Full.Good K O Z → Z.length = L + 1 → L ≤ M → Stmt K O Z L) :
    ∀ (e : Nat) (X : List R) (L : Nat), L1Full.Good K O X → X.length = L + 1 → L ≤ M + e → Stmt K O X (L + e)
  | 0, X, L, hg, hX, hL => base X L hg hX hL
  | e + 1, [], L, _, hX, _ => absurd hX (fun h => Nat.noConfusion h)
  | e + 1, x0 :: Y, 0, _, hX, _ => by
    have hY : Y.length = 0 := Nat.succ.inj hX
    have g := BondLCBig.bond_lc_big K O h1 (x0 :: Y) (0 + (e + 1))
      (by show Y.length + 1 + (Y.length + 1) ≤ 0 + (e + 1) + 2 + 1
          rw [hY]
          exact Nat.le_trans (Nat.le_succ 2) (Nat.le_trans (Nat.le_add_left 3 (0 + (e + 1))) (Nat.le_of_eq (by lib_nat))))
    exact g
  | e + 1, x0 :: Y, L + 1, hg, hX, hL => by
    have hY : Y.length = L + 1 := Nat.succ.inj hX
    have hL' : L ≤ M + e := Nat.le_of_succ_le_succ (Nat.le_trans hL (Nat.le_of_eq (by lib_nat)))
    have ih := diag_up F h1 h10 M base e Y L (AInd.good_tail K O x0 Y hg) hY hL'
    have hT : Y.length ≤ L + e + 1 := by rw [hY]; exact Nat.succ_le_succ (Nat.le_add_right L e)
    have g := step K O F h1 h10 x0 Y hg L hY (L + e) hT ih
    rw [show L + 1 + (e + 1) = L + e + 2 by lib_nat]
    exact g

end DiagUp

#print axioms DiagUp.combine
#print axioms DiagUp.step
#print axioms DiagUp.diag_up
