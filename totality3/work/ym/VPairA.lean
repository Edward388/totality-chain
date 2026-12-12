/-
  ym/VPairA — T45, G56e-4b5f (a), large L, pair route (4b5f-6e, step e6): the theta weight A of a pair is nonnegative.
  A = M² − 2U(M+1)² + V(M+2)² with U = Z^{2M+1}, V = U²Z², x = (2M+1)(1 − Z), D = 1 − U − xU ≥ 0 (VPairB.one_sub_ge).
  A is a convex quadratic in 1 − U, so
      (1 + x)²·A = F1 + D·F2 + Z²(M+2)²·D²                                              (quad)
  with F1 = (1+x)²A(x/(1+x)), F2 = (1+x)A′(x/(1+x)). With y = M²(1 − Z): M⁴F1 = G1(M, y), M⁴F2 = G2(M, y) (integer
  polynomials), and for M = 30 + α, y = 3 + b (α, b ≥ 0, 100b ≤ 19M²) the shifted G1 has nonnegative coefficients and
  100·G2 = Σ T_ij α^i b^j + 2(α+32)²·b·(19M² − 100b) with T_ij ≥ 0.                    (generator work/cert/e6/gen_vpaira.py)
      A_core   M = 30 + α, M²(1 − Z) = 3 + b, 0 ≤ b, 100b ≤ 19M², xU ≤ 1 − U  ⇒  0 ≤ A
  Lean 4 core only, no axioms.
-/
import ym.VPairB
import ym.QuatUnit
import ym.RingZ

namespace VPairA

open YMChain SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def G1 (m y : R) : R := (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (cN K 4) (K.mul K.one (K.mul (K.mul K.one y) y)))) (K.mul (cN K 4) (K.mul (K.mul K.one m) (K.mul (K.mul K.one y) y)))) (K.neg (K.mul (cN K 10) (K.mul (K.mul (K.mul K.one m) m) (K.mul K.one y))))) (K.mul (cN K 2) (K.mul (K.mul (K.mul K.one m) m) (K.mul (K.mul K.one y) y)))) (K.neg (K.mul (cN K 16) (K.mul (K.mul (K.mul (K.mul K.one m) m) m) (K.mul K.one y))))) (K.mul (cN K 4) (K.mul (K.mul (K.mul (K.mul K.one m) m) m) (K.mul (K.mul K.one y) y)))) (K.mul (cN K 2) (K.mul (K.mul (K.mul (K.mul (K.mul K.one m) m) m) m) K.one))) (K.neg (K.mul (cN K 10) (K.mul (K.mul (K.mul (K.mul (K.mul K.one m) m) m) m) (K.mul K.one y))))) (K.mul (cN K 4) (K.mul (K.mul (K.mul (K.mul (K.mul K.one m) m) m) m) (K.mul (K.mul K.one y) y))))

def G2 (m y : R) : R := (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.neg (K.mul (cN K 8) (K.mul K.one (K.mul (K.mul K.one y) y))))) (K.neg (K.mul (cN K 8) (K.mul (K.mul K.one m) (K.mul (K.mul K.one y) y))))) (K.mul (cN K 18) (K.mul (K.mul (K.mul K.one m) m) (K.mul K.one y)))) (K.neg (K.mul (cN K 2) (K.mul (K.mul (K.mul K.one m) m) (K.mul (K.mul K.one y) y))))) (K.mul (cN K 24) (K.mul (K.mul (K.mul (K.mul K.one m) m) m) (K.mul K.one y)))) (K.neg (K.mul (cN K 6) (K.mul (K.mul (K.mul (K.mul (K.mul K.one m) m) m) m) K.one)))) (K.mul (cN K 14) (K.mul (K.mul (K.mul (K.mul (K.mul K.one m) m) m) m) (K.mul K.one y)))) (K.neg (K.mul (cN K 4) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one m) m) m) m) m) K.one)))) (K.mul (cN K 4) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one m) m) m) m) m) (K.mul K.one y))))

/-- F1 = (2 − δP)(1+x)² + (2δP − 2(2m+3))x(1+x) + Z²P x²,  Z = 1 − w, δ = 1 − Z², P = (m+2)², x = (2m+1)w -/
def F1 (m w : R) : R := (K.add (K.add (K.mul (K.add (cN K 2) (K.neg (K.mul (K.add K.one (K.neg (K.mul (K.add K.one (K.neg w)) (K.add K.one (K.neg w))))) (K.mul (K.add m (cN K 2)) (K.add m (cN K 2)))))) (K.mul (K.add K.one (K.mul (K.add (K.mul (cN K 2) m) K.one) w)) (K.add K.one (K.mul (K.add (K.mul (cN K 2) m) K.one) w)))) (K.mul (K.add (K.mul (cN K 2) (K.mul (K.add K.one (K.neg (K.mul (K.add K.one (K.neg w)) (K.add K.one (K.neg w))))) (K.mul (K.add m (cN K 2)) (K.add m (cN K 2))))) (K.neg (K.mul (cN K 2) (K.add (K.mul (cN K 2) m) (cN K 3))))) (K.mul (K.mul (K.add (K.mul (cN K 2) m) K.one) w) (K.add K.one (K.mul (K.add (K.mul (cN K 2) m) K.one) w))))) (K.mul (K.mul (K.mul (K.add K.one (K.neg w)) (K.add K.one (K.neg w))) (K.mul (K.add m (cN K 2)) (K.add m (cN K 2)))) (K.mul (K.mul (K.add (K.mul (cN K 2) m) K.one) w) (K.mul (K.add (K.mul (cN K 2) m) K.one) w))))

/-- F2 = (2δP − 2(2m+3))(1+x) + 2Z²P x -/
def F2 (m w : R) : R := (K.add (K.mul (K.add (K.mul (cN K 2) (K.mul (K.add K.one (K.neg (K.mul (K.add K.one (K.neg w)) (K.add K.one (K.neg w))))) (K.mul (K.add m (cN K 2)) (K.add m (cN K 2))))) (K.neg (K.mul (cN K 2) (K.add (K.mul (cN K 2) m) (cN K 3))))) (K.add K.one (K.mul (K.add (K.mul (cN K 2) m) K.one) w))) (K.mul (cN K 2) (K.mul (K.mul (K.mul (K.add K.one (K.neg w)) (K.add K.one (K.neg w))) (K.mul (K.add m (cN K 2)) (K.add m (cN K 2)))) (K.mul (K.add (K.mul (cN K 2) m) K.one) w))))

theorem eF1 (m w : R) : K.mul (K.mul (K.mul m m) (K.mul m m)) (F1 K m w) = G1 K m (K.mul (K.mul m m) w) := by
  unfold F1 G1 SU2Char.cN; ring_z

theorem eF2 (m w : R) : K.mul (K.mul (K.mul m m) (K.mul m m)) (F2 K m w) = G2 K m (K.mul (K.mul m m) w) := by
  unfold F2 G2 SU2Char.cN; ring_z

theorem sG1 (α b : R) : G1 K (K.add (cN K 30) α) (K.add (cN K 3) b) = (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (cN K 6146316) (K.mul K.one K.one))) (K.mul (cN K 11558544) (K.mul K.one (K.mul K.one b)))) (K.mul (cN K 3349924) (K.mul K.one (K.mul (K.mul K.one b) b)))) (K.mul (cN K 830916) (K.mul (K.mul K.one α) K.one))) (K.mul (cN K 1533744) (K.mul (K.mul K.one α) (K.mul K.one b)))) (K.mul (cN K 442924) (K.mul (K.mul K.one α) (K.mul (K.mul K.one b) b)))) (K.mul (cN K 42108) (K.mul (K.mul (K.mul K.one α) α) K.one))) (K.mul (cN K 76322) (K.mul (K.mul (K.mul K.one α) α) (K.mul K.one b)))) (K.mul (cN K 21962) (K.mul (K.mul (K.mul K.one α) α) (K.mul (K.mul K.one b) b)))) (K.mul (cN K 948) (K.mul (K.mul (K.mul (K.mul K.one α) α) α) K.one))) (K.mul (cN K 1688) (K.mul (K.mul (K.mul (K.mul K.one α) α) α) (K.mul K.one b)))) (K.mul (cN K 484) (K.mul (K.mul (K.mul (K.mul K.one α) α) α) (K.mul (K.mul K.one b) b)))) (K.mul (cN K 8) (K.mul (K.mul (K.mul (K.mul (K.mul K.one α) α) α) α) K.one))) (K.mul (cN K 14) (K.mul (K.mul (K.mul (K.mul (K.mul K.one α) α) α) α) (K.mul K.one b)))) (K.mul (cN K 4) (K.mul (K.mul (K.mul (K.mul (K.mul K.one α) α) α) α) (K.mul (K.mul K.one b) b)))) := by
  unfold G1 SU2Char.cN; ring_z

theorem sG2 (α b : R) : K.mul (cN K 100) (G2 K (K.add (cN K 30) α) (K.add (cN K 3) b))
    = K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (cN K 22553416800) (K.mul K.one K.one))) (K.mul (cN K 10884170400) (K.mul K.one (K.mul K.one b)))) (K.mul (cN K 3648448800) (K.mul (K.mul K.one α) K.one))) (K.mul (cN K 1773187680) (K.mul (K.mul K.one α) (K.mul K.one b)))) (K.mul (cN K 236091600) (K.mul (K.mul (K.mul K.one α) α) K.one))) (K.mul (cN K 115557568) (K.mul (K.mul (K.mul K.one α) α) (K.mul K.one b)))) (K.mul (cN K 7639200) (K.mul (K.mul (K.mul (K.mul K.one α) α) α) K.one))) (K.mul (cN K 3765688) (K.mul (K.mul (K.mul (K.mul K.one α) α) α) (K.mul K.one b)))) (K.mul (cN K 123600) (K.mul (K.mul (K.mul (K.mul (K.mul K.one α) α) α) α) K.one))) (K.mul (cN K 61362) (K.mul (K.mul (K.mul (K.mul (K.mul K.one α) α) α) α) (K.mul K.one b)))) (K.mul (cN K 800) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one α) α) α) α) α) K.one))) (K.mul (cN K 400) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one α) α) α) α) α) (K.mul K.one b))))
      (K.mul (K.mul (cN K 2) (K.mul (K.add α (cN K 32)) (K.add α (cN K 32))))
        (K.mul b (K.add (K.mul (cN K 19) (K.mul (K.add (cN K 30) α) (K.add (cN K 30) α))) (K.neg (K.mul (cN K 100) b))))) := by
  unfold G2 SU2Char.cN; ring_z

/-- the convex-quadratic identity -/
theorem quad (m w U : R) :
    K.mul (K.mul (K.add K.one (K.mul (K.add (K.mul (cN K 2) m) K.one) w)) (K.add K.one (K.mul (K.add (K.mul (cN K 2) m) K.one) w))) (K.add (K.add (K.mul m m) (K.neg (K.mul (K.add U U) (K.mul (K.add m K.one) (K.add m K.one))))) (K.mul (K.mul (K.mul U U) (K.mul (K.add K.one (K.neg w)) (K.add K.one (K.neg w)))) (K.mul (K.add m (cN K 2)) (K.add m (cN K 2)))))
      = K.add (K.add (F1 K m w) (K.mul (K.add (K.add K.one (K.neg U)) (K.neg (K.mul (K.mul (K.add (K.mul (cN K 2) m) K.one) w) U))) (F2 K m w))) (K.mul (K.mul (K.mul (K.add K.one (K.neg w)) (K.add K.one (K.neg w))) (K.mul (K.add m (cN K 2)) (K.add m (cN K 2)))) (K.mul (K.add (K.add K.one (K.neg U)) (K.neg (K.mul (K.mul (K.add (K.mul (cN K 2) m) K.one) w) U))) (K.add (K.add K.one (K.neg U)) (K.neg (K.mul (K.mul (K.add (K.mul (cN K 2) m) K.one) w) U))))) := by
  unfold F1 F2 SU2Char.cN; ring_z

theorem nn_add (a b : R) (ha : O.le K.zero a) (hb : O.le K.zero b) : O.le K.zero (K.add a b) :=
  O.le_trans _ _ _ (R2aAbs.leq K O K.zero (K.add K.zero K.zero) (by lib_ring)) (O.add_le_add _ _ _ _ ha hb)

theorem le_add_r (x y : R) (hy : O.le K.zero y) : O.le x (K.add x y) :=
  O.le_trans _ _ _ (R2aAbs.leq K O x (K.add x K.zero) (by lib_ring)) (O.add_le_add _ _ _ _ (O.le_refl x) hy)

theorem one_le_mul (h1 : O.le K.zero K.one) (a b : R) (ha : O.le K.one a) (hb : O.le K.one b) : O.le K.one (K.mul a b) := by
  have := O.mul_le_mul_right _ _ b ha (O.le_trans _ _ _ h1 hb)
  exact O.le_trans _ _ _ hb (O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring)) this)

theorem one_le_cN (h1 : O.le K.zero K.one) (n : Nat) : O.le K.one (cN K (n + 1)) := by
  have := O.add_le_add _ _ _ _ (O.le_refl K.one) (SU2CharExp.cN_nn K O h1 n)
  exact O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring)) (O.le_trans _ _ _ this (R2aAbs.leq K O _ _ (by unfold SU2Char.cN; rfl)))

set_option maxHeartbeats 0 in
/-- the cancellation step with m, w, U atomic -/
theorem A_gen (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (m w U : R) (g1 : O.le K.one m) (hw : O.le K.zero w)
    (hD : O.le K.zero (K.add (K.add K.one (K.neg U)) (K.neg (K.mul (K.mul (K.add (K.mul (cN K 2) m) K.one) w) U))))
    (f1 : O.le K.zero (K.mul (K.mul (K.mul m m) (K.mul m m)) (F1 K m w)))
    (f2 : O.le K.zero (K.mul (cN K 100) (K.mul (K.mul (K.mul m m) (K.mul m m)) (F2 K m w)))) :
    O.le K.zero (K.add (K.add (K.mul m m) (K.neg (K.mul (K.add U U) (K.mul (K.add m K.one) (K.add m K.one))))) (K.mul (K.mul (K.mul U U) (K.mul (K.add K.one (K.neg w)) (K.add K.one (K.neg w)))) (K.mul (K.add m (cN K 2)) (K.add m (cN K 2))))) := by
  have m0 : O.le K.zero m := O.le_trans _ _ _ h1 g1
  have m4 : O.le K.zero (K.mul (K.mul m m) (K.mul m m)) := O.mul_nonneg _ _ (QuatUnit.sq_nn K O _) (QuatUnit.sq_nn K O _)
  have s1 := O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 100) f1
  have s2 := O.mul_nonneg _ _ hD f2
  have s3 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 100) m4)
    (O.mul_nonneg _ _ (O.mul_nonneg _ _ (QuatUnit.sq_nn K O (K.add K.one (K.neg w))) (QuatUnit.sq_nn K O (K.add m (cN K 2)))) (QuatUnit.sq_nn K O (K.add (K.add K.one (K.neg U)) (K.neg (K.mul (K.mul (K.add (K.mul (cN K 2) m) K.one) w) U)))))
  have tot := O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ s1 s2) s3
  have x0 : O.le K.zero (K.mul (K.add (K.mul (cN K 2) m) K.one) w) := O.mul_nonneg _ _ (O.le_trans _ _ _ h1 (O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring))
    (O.add_le_add _ _ _ _ (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 2) m0) (O.le_refl K.one)))) hw
  have gx : O.le K.one (K.add K.one (K.mul (K.add (K.mul (cN K 2) m) K.one) w)) := le_add_r K O K.one _ x0
  have gm2 := one_le_mul K O h1 _ _ g1 g1
  have gc : O.le K.one (K.mul (K.mul (cN K 100) (K.mul (K.mul m m) (K.mul m m))) (K.mul (K.add K.one (K.mul (K.add (K.mul (cN K 2) m) K.one) w)) (K.add K.one (K.mul (K.add (K.mul (cN K 2) m) K.one) w)))) :=
    one_le_mul K O h1 _ _ (one_le_mul K O h1 _ _ (one_le_cN K O h1 99 : O.le K.one (cN K 100)) (one_le_mul K O h1 _ _ gm2 gm2))
      (one_le_mul K O h1 _ _ gx gx)
  have c0 := O.le_trans _ _ _ h1 gc
  have cne : K.mul (K.mul (cN K 100) (K.mul (K.mul m m) (K.mul m m))) (K.mul (K.add K.one (K.mul (K.add (K.mul (cN K 2) m) K.one) w)) (K.add K.one (K.mul (K.add (K.mul (cN K 2) m) K.one) w))) ≠ K.zero := by
    intro e; rw [e] at gc; exact h10 (O.le_antisymm _ _ gc h1)
  apply O.pos_cancel _ _ _ c0 cne
  have e : K.mul (K.add (K.add (K.mul m m) (K.neg (K.mul (K.add U U) (K.mul (K.add m K.one) (K.add m K.one))))) (K.mul (K.mul (K.mul U U) (K.mul (K.add K.one (K.neg w)) (K.add K.one (K.neg w)))) (K.mul (K.add m (cN K 2)) (K.add m (cN K 2))))) (K.mul (K.mul (cN K 100) (K.mul (K.mul m m) (K.mul m m))) (K.mul (K.add K.one (K.mul (K.add (K.mul (cN K 2) m) K.one) w)) (K.add K.one (K.mul (K.add (K.mul (cN K 2) m) K.one) w))))
      = K.mul (K.mul (cN K 100) (K.mul (K.mul m m) (K.mul m m))) (K.mul (K.mul (K.add K.one (K.mul (K.add (K.mul (cN K 2) m) K.one) w)) (K.add K.one (K.mul (K.add (K.mul (cN K 2) m) K.one) w))) (K.add (K.add (K.mul m m) (K.neg (K.mul (K.add U U) (K.mul (K.add m K.one) (K.add m K.one))))) (K.mul (K.mul (K.mul U U) (K.mul (K.add K.one (K.neg w)) (K.add K.one (K.neg w)))) (K.mul (K.add m (cN K 2)) (K.add m (cN K 2)))))) := by
    lib_ring
  rw [e, quad K m w U]
  exact O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring)) (O.le_trans _ _ _ tot (R2aAbs.leq K O _ _ (by lib_ring)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
/-- **the theta weight A ≥ 0** (atoms: M = 30 + α, w = 1 − Z, U = Z^{2M+1}) -/
theorem A_core (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (α b w U : R) (hα : O.le K.zero α) (hb : O.le K.zero b)
    (hw : O.le K.zero w)
    (hy : K.mul (K.mul (K.add (cN K 30) α) (K.add (cN K 30) α)) w = K.add (cN K 3) b)
    (hb1 : O.le (K.mul (cN K 100) b) (K.mul (cN K 19) (K.mul (K.add (cN K 30) α) (K.add (cN K 30) α))))
    (og : O.le (K.mul (K.mul (K.add (K.mul (cN K 2) (K.add (cN K 30) α)) K.one) w) U) (K.add K.one (K.neg U))) :
    O.le K.zero (K.add (K.add (K.mul (K.add (cN K 30) α) (K.add (cN K 30) α)) (K.neg (K.mul (K.add U U) (K.mul (K.add (K.add (cN K 30) α) K.one) (K.add (K.add (cN K 30) α) K.one))))) (K.mul (K.mul (K.mul U U) (K.mul (K.add K.one (K.neg w)) (K.add K.one (K.neg w)))) (K.mul (K.add (K.add (cN K 30) α) (cN K 2)) (K.add (K.add (cN K 30) α) (cN K 2))))) := by
  have f1 : O.le K.zero (K.mul (K.mul (K.mul (K.add (cN K 30) α) (K.add (cN K 30) α)) (K.mul (K.add (cN K 30) α) (K.add (cN K 30) α))) (F1 K (K.add (cN K 30) α) w)) := by
    rw [eF1, hy, sG1]
    exact (nn_add K O _ _ (nn_add K O _ _ (nn_add K O _ _ (nn_add K O _ _ (nn_add K O _ _ (nn_add K O _ _ (nn_add K O _ _ (nn_add K O _ _ (nn_add K O _ _ (nn_add K O _ _ (nn_add K O _ _ (nn_add K O _ _ (nn_add K O _ _ (nn_add K O _ _ (nn_add K O _ _ (O.le_refl K.zero) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 6146316) (O.mul_nonneg _ _ h1 h1))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 11558544) (O.mul_nonneg _ _ h1 (O.mul_nonneg _ _ h1 hb)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 3349924) (O.mul_nonneg _ _ h1 (O.mul_nonneg _ _ (O.mul_nonneg _ _ h1 hb) hb)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 830916) (O.mul_nonneg _ _ (O.mul_nonneg _ _ h1 hα) h1))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 1533744) (O.mul_nonneg _ _ (O.mul_nonneg _ _ h1 hα) (O.mul_nonneg _ _ h1 hb)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 442924) (O.mul_nonneg _ _ (O.mul_nonneg _ _ h1 hα) (O.mul_nonneg _ _ (O.mul_nonneg _ _ h1 hb) hb)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 42108) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ h1 hα) hα) h1))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 76322) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ h1 hα) hα) (O.mul_nonneg _ _ h1 hb)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 21962) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ h1 hα) hα) (O.mul_nonneg _ _ (O.mul_nonneg _ _ h1 hb) hb)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 948) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ h1 hα) hα) hα) h1))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 1688) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ h1 hα) hα) hα) (O.mul_nonneg _ _ h1 hb)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 484) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ h1 hα) hα) hα) (O.mul_nonneg _ _ (O.mul_nonneg _ _ h1 hb) hb)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 8) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ h1 hα) hα) hα) hα) h1))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 14) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ h1 hα) hα) hα) hα) (O.mul_nonneg _ _ h1 hb)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 4) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ h1 hα) hα) hα) hα) (O.mul_nonneg _ _ (O.mul_nonneg _ _ h1 hb) hb))))
  have f2 : O.le K.zero (K.mul (cN K 100) (K.mul (K.mul (K.mul (K.add (cN K 30) α) (K.add (cN K 30) α)) (K.mul (K.add (cN K 30) α) (K.add (cN K 30) α))) (F2 K (K.add (cN K 30) α) w))) := by
    rw [eF2, hy, sG2]
    have t := (nn_add K O _ _ (nn_add K O _ _ (nn_add K O _ _ (nn_add K O _ _ (nn_add K O _ _ (nn_add K O _ _ (nn_add K O _ _ (nn_add K O _ _ (nn_add K O _ _ (nn_add K O _ _ (nn_add K O _ _ (nn_add K O _ _ (O.le_refl K.zero) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 22553416800) (O.mul_nonneg _ _ h1 h1))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 10884170400) (O.mul_nonneg _ _ h1 (O.mul_nonneg _ _ h1 hb)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 3648448800) (O.mul_nonneg _ _ (O.mul_nonneg _ _ h1 hα) h1))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 1773187680) (O.mul_nonneg _ _ (O.mul_nonneg _ _ h1 hα) (O.mul_nonneg _ _ h1 hb)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 236091600) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ h1 hα) hα) h1))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 115557568) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ h1 hα) hα) (O.mul_nonneg _ _ h1 hb)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 7639200) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ h1 hα) hα) hα) h1))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 3765688) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ h1 hα) hα) hα) (O.mul_nonneg _ _ h1 hb)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 123600) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ h1 hα) hα) hα) hα) h1))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 61362) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ h1 hα) hα) hα) hα) (O.mul_nonneg _ _ h1 hb)))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 800) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ h1 hα) hα) hα) hα) hα) h1))) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 400) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ h1 hα) hα) hα) hα) hα) (O.mul_nonneg _ _ h1 hb))))
    have r := O.mul_nonneg _ _ (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 2) (QuatUnit.sq_nn K O (K.add α (cN K 32))))
      (O.mul_nonneg _ _ hb (VHPart.le_sub K O _ _ hb1))
    exact nn_add K O _ _ t r
  have hD : O.le K.zero (K.add (K.add K.one (K.neg U)) (K.neg (K.mul (K.mul (K.add (K.mul (cN K 2) (K.add (cN K 30) α)) K.one) w) U))) :=
    O.le_trans _ _ _ (VHPart.le_sub K O _ _ og) (R2aAbs.leq K O _ _ (by lib_ring))
  have g1 : O.le K.one (K.add (cN K 30) α) := O.le_trans _ _ _ (one_le_cN K O h1 29 : O.le K.one (cN K 30)) (le_add_r K O (cN K 30) α hα)
  exact A_gen K O h1 h10 (K.add (cN K 30) α) w U g1 hw hD f1 f2

end VPairA

#print axioms VPairA.eF1
#print axioms VPairA.eF2
#print axioms VPairA.sG1
#print axioms VPairA.sG2
#print axioms VPairA.quad
#print axioms VPairA.nn_add
#print axioms VPairA.le_add_r
#print axioms VPairA.one_le_mul
#print axioms VPairA.one_le_cN
#print axioms VPairA.A_gen
#print axioms VPairA.A_core
