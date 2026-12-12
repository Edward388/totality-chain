/-
  ym/SU2Sum — T45C-CL1-G-b: for SU(2) (level j, dimension j + 1) the weighted bond-moving weight of
  ym/FusionCone2 is bounded termwise by the split weights of ym/LevSum, with x = 4 y⁴:
      (j + 1)² h_{jk}(y) ≤ (k + 1)² (low(j, k) + tl_x(j, k)),
  so summing over j (LevSum.sum_low, LevSum.sum_tl) gives Σ_j (j + 1)² h_{jk} ≤ (k + 1)² (k + 1 + 2x) for 8y⁴ ≤ 1.
    hwS          h_{jk}(y) for the SU(2) levels
    tl_dist      tl_x(j, k) = x^{|j − k|} for j > k
    cast_sq      (j + 1)² ≤ (k + 1)² (|j − k| + 1)² in the ring
    term_sq      the termwise bound
    sum_add      sums of sums
    sum_sq       the summed bound
  Lean 4 core only, no axioms.
-/
import ym.LevSum
import ym.LevTerm
import ym.FusionCone2
import ym.ConeBound
import ym.GKS2
import ym.TripleE
import ym.B2Box
import ym.AreaLower
import ym.GaussMom

namespace SU2Sum

open YMChain LinkIntegral ExpProdE SU2Char CgSplit LevSum

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- h_{jk}(y) for the SU(2) levels (the weight of ym/FusionCone2.hw with lev = id) -/
def hwS (y : R) (j k : Nat) : R :=
  cond (Nat.ble j k) K.one (pwR K y (dist j k + dist j k + (dist j k + dist j k)))

theorem tl_dist (x : R) (j k : Nat) (h : k < j) : tl K x j k = pwR K x (dist j k) := by
  have hd := FusionCone2.dist_le_add j k (Nat.le_of_lt h)
  cases hD : dist j k with
  | zero => rw [hD, Nat.add_zero] at hd; rw [hd] at h; exact absurd h (Nat.lt_irrefl _)
  | succ e =>
    rw [hD] at hd
    rw [← hd, show k + (e + 1) = k + e + 1 by lib_nat, tl_val K x k e]

theorem cast_sq (h1 : O.le K.zero K.one) (j k : Nat) :
    O.le (K.mul (cN K (j + 1)) (cN K (j + 1)))
      (K.mul (K.mul (cN K (k + 1)) (cN K (k + 1))) (K.mul (cN K (dist j k + 1)) (cN K (dist j k + 1)))) := by
  have m := GaussMom.cN_mono K O h1 _ _ (LevTerm.sq_le j k)
  rw [SU2CharExp.cN_mul K, SU2CharExp.cN_mul K, SU2CharExp.cN_mul K, SU2CharExp.cN_mul K] at m
  exact m

theorem ble_false_lt : ∀ a b : Nat, Nat.ble a b = false → b < a
  | 0, 0, h => Bool.noConfusion h
  | 0, _ + 1, h => Bool.noConfusion h
  | a + 1, 0, _ => Nat.succ_pos a
  | a + 1, b + 1, h => Nat.succ_lt_succ (ble_false_lt a b h)

/-- **termwise bound** -/
theorem term_sq (h1 : O.le K.zero K.one) (y : R) (hy0 : O.le K.zero y) (j k : Nat) :
    O.le (K.mul (K.mul (cN K (j + 1)) (cN K (j + 1))) (hwS K y j k))
      (K.mul (K.mul (cN K (k + 1)) (cN K (k + 1)))
        (K.add (low K j k) (tl K (K.mul (K.mul (SU2Strong4D.two K) (SU2Strong4D.two K))
          (K.mul (K.mul y y) (K.mul y y))) j k))) := by
  unfold hwS
  cases hb : Nat.ble j k with
  | true =>
    have hle : j ≤ k := Nat.le_of_ble_eq_true hb
    show O.le (K.mul _ K.one) _
    rw [low_le K j k hle, tl_le K _ j k hle, DetChain.add_zero', K.mul_comm _ K.one, K.one_mul,
      K.mul_comm _ K.one, K.one_mul]
    have c := GaussMom.cN_mono K O h1 (j + 1) (k + 1) (Nat.succ_le_succ hle)
    exact GaussMom.mul_le2 K O _ _ _ _ (B2Box.cN_nn K O h1 _) (B2Box.cN_nn K O h1 _) c c
  | false =>
    have hlt : k < j := ble_false_lt j k hb
    show O.le (K.mul _ (pwR K y _)) _
    rw [low_gt K j k hlt, K.zero_add, tl_dist K _ j k hlt]
    generalize hD : dist j k = D
    have cs := cast_sq K O h1 j k
    rw [hD] at cs
    -- (D + 1) ≤ 2^D
    have p2 := ConeBound.cN_le_pow2 K O h1 D
    have q := GaussMom.mul_le2 K O _ _ _ _ (B2Box.cN_nn K O h1 _) (B2Box.cN_nn K O h1 _) p2 p2
    have kk : O.le K.zero (K.mul (cN K (k + 1)) (cN K (k + 1))) :=
      O.mul_nonneg _ _ (B2Box.cN_nn K O h1 _) (B2Box.cN_nn K O h1 _)
    have q2 := ExpProdTail.mul_le_l K O _ kk q
    have s := O.le_trans _ _ _ cs q2
    have py := AreaLower.pw_nn K O y hy0 h1 (D + D + (D + D))
    have s2 := O.mul_le_mul_right _ _ _ s py
    refine O.le_trans _ _ _ s2 (TripleE.le_of_eq' K O _ _ ?_)
    rw [GKS2.pwR_mul K, GKS2.pwR_mul K, GKS2.pwR_mul K, GKS2.pwR_mul K,
      GKS.pwR_add K y (D + D), GKS.pwR_add K y D]
    lib_ring

theorem sum_add (f g : Nat → R) : ∀ n, sumR K (fun j => K.add (f j) (g j)) n = K.add (sumR K f n) (sumR K g n)
  | 0 => by show K.zero = K.add K.zero K.zero; rw [K.zero_add]
  | n + 1 => by
    show K.add (sumR K (fun j => K.add (f j) (g j)) n) (K.add (f n) (g n)) =
      K.add (K.add (sumR K f n) (f n)) (K.add (sumR K g n) (g n))
    rw [sum_add f g n]; lib_ring

/-- **summed bound** -/
theorem sum_sq (h1 : O.le K.zero K.one) (y : R) (hy0 : O.le K.zero y)
    (hx : O.le (K.add (K.mul (K.mul (SU2Strong4D.two K) (SU2Strong4D.two K)) (K.mul (K.mul y y) (K.mul y y)))
      (K.mul (K.mul (SU2Strong4D.two K) (SU2Strong4D.two K)) (K.mul (K.mul y y) (K.mul y y)))) K.one) (k L : Nat) :
    O.le (sumR K (fun j => K.mul (K.mul (cN K (j + 1)) (cN K (j + 1))) (hwS K y j k)) L)
      (K.mul (K.mul (cN K (k + 1)) (cN K (k + 1))) (K.add (cN K (k + 1)) K.one)) := by
  let x := K.mul (K.mul (SU2Strong4D.two K) (SU2Strong4D.two K)) (K.mul (K.mul y y) (K.mul y y))
  have t0 : O.le K.zero (SU2Strong4D.two K) := by
    have := O.add_le_add _ _ _ _ h1 h1; rw [K.zero_add] at this; exact this
  have hx0 : O.le K.zero x :=
    O.mul_nonneg _ _ (O.mul_nonneg _ _ t0 t0) (O.mul_nonneg _ _ (O.mul_nonneg _ _ hy0 hy0) (O.mul_nonneg _ _ hy0 hy0))
  have s := FusionCone.sumR_mono K O _ _ (fun j => term_sq K O h1 y hy0 j k) L
  rw [sumR_smul] at s
  have kk : O.le K.zero (K.mul (cN K (k + 1)) (cN K (k + 1))) :=
    O.mul_nonneg _ _ (B2Box.cN_nn K O h1 _) (B2Box.cN_nn K O h1 _)
  refine O.le_trans _ _ _ s (ExpProdTail.mul_le_l K O _ kk ?_)
  rw [sum_add K]
  exact O.add_le_add _ _ _ _ (LevSum.sum_low K O h1 k L) (O.le_trans _ _ _ (LevSum.sum_tl K O h1 x hx0 hx k L) hx)

end SU2Sum

#print axioms SU2Sum.tl_dist
#print axioms SU2Sum.cast_sq
#print axioms SU2Sum.ble_false_lt
#print axioms SU2Sum.term_sq
#print axioms SU2Sum.sum_add
#print axioms SU2Sum.sum_sq
