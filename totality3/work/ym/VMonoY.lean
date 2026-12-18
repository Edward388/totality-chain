/-
  ym/VMonoY — T45, W-pos, pair route, region I-b: monomial bounds on the wedge 0 ≤ 10y ≤ 3, 0 ≤ 8x ≤ y² (with
  y = 1 − w, x = 1 − Z; on region I one has 3x ≤ u², 41u ≤ 25y, so 8x ≤ y²).  A monomial y^p x^e with
  p + 2e = 11 + k is at most y^11 · (3/10)^k / 8^e:
    yk      10^k·y^k ≤ 3^k
    xe      8^e·x^e ≤ y^e·y^e
    tl      D·(c·y^p·x^e) ≤ y^11·N           for D = m·8^e·10^k, N = m·c·3^k   (terms of VRemMaj.evl)
    th      D·(c·y^11·y^r·x^e) ≤ y^11·N      for r + 2e = k                    (terms of VRemMaj.evh)
    add_step, zero_step                      sums of such bounds
  Lean 4 core only, no axioms.
-/
import ym.VRemMaj
import ym.Homog
import ym.SU2CharExp
import ym.R2aAbs

namespace VMonoY

open DetChain LibRing SU2Char

variable {R : Type} (K : CRing R) (O : YMChain.ORing K)

theorem yk (h1 : O.le K.zero K.one) (y : R) (hy0 : O.le K.zero y) (hy : O.le (K.mul (cN K 10) y) (cN K 3)) (k : Nat) :
    O.le (K.mul (cN K (10 ^ k)) (pw K y k)) (cN K (3 ^ k)) := by
  have b := VRemMaj.pw_le K O h1 _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 10) hy0) hy k
  rw [Homog.pw_mul K, VRemMaj.pw_cN K, VRemMaj.pw_cN K] at b
  exact b

theorem xe (h1 : O.le K.zero K.one) (y x : R) (hx : O.le K.zero x) (hxy : O.le (K.mul (cN K 8) x) (K.mul y y)) (e : Nat) :
    O.le (K.mul (cN K (8 ^ e)) (pw K x e)) (K.mul (pw K y e) (pw K y e)) := by
  have b := VRemMaj.pw_le K O h1 _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 8) hx) hxy e
  rw [Homog.pw_mul K, Homog.pw_mul K, VRemMaj.pw_cN K] at b
  exact b

/-- the core step: (8^e x^e)·M ≤ (y^e y^e)·M, then y^p y^e y^e = y^11 y^k and 10^k y^k ≤ 3^k -/
theorem core (h1 : O.le K.zero K.one) (y x : R) (hy0 : O.le K.zero y) (hy : O.le (K.mul (cN K 10) y) (cN K 3))
    (hx : O.le K.zero x) (hxy : O.le (K.mul (cN K 8) x) (K.mul y y)) (P : R) (hP : O.le K.zero P) (e k : Nat)
    (hQ : K.mul P (K.mul (pw K y e) (pw K y e)) = K.mul (pw K y 11) (pw K y k)) (mc : R) (hmc : O.le K.zero mc) :
    O.le (K.mul (K.mul (cN K (8 ^ e)) (pw K x e)) (K.mul mc (K.mul (cN K (10 ^ k)) P)))
      (K.mul (pw K y 11) (K.mul mc (cN K (3 ^ k)))) := by
  have X := xe K O h1 y x hx hxy e
  have Y := yk K O h1 y hy0 hy k
  have n10 := B2Box.cN_nn K O h1 (10 ^ k)
  have s1 := O.mul_le_mul_right _ _ (K.mul mc (K.mul (cN K (10 ^ k)) P)) X (O.mul_nonneg _ _ hmc (O.mul_nonneg _ _ n10 hP))
  have y11 := PolyBox.pw_nn K O h1 y hy0 11
  have s2 := O.mul_le_mul_right _ _ (K.mul mc (pw K y 11)) Y (O.mul_nonneg _ _ hmc y11)
  refine O.le_trans _ _ _ s1 (O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) (O.le_trans _ _ _ s2 (R2aAbs.leq K O _ _ ?_)))
  · have e1 : K.mul (K.mul (pw K y e) (pw K y e)) (K.mul mc (K.mul (cN K (10 ^ k)) P)) =
        K.mul (K.mul P (K.mul (pw K y e) (pw K y e))) (K.mul mc (cN K (10 ^ k))) := by
      generalize K.mul (pw K y e) (pw K y e) = B
      generalize cN K (10 ^ k) = T
      lib_ring
    rw [e1, hQ]
    generalize pw K y 11 = A
    generalize pw K y k = B
    generalize cN K (10 ^ k) = T
    lib_ring
  · generalize pw K y 11 = A
    generalize cN K (3 ^ k) = T
    lib_ring

/-- a term of VRemMaj.evl -/
theorem tl (h1 : O.le K.zero K.one) (y x : R) (hy0 : O.le K.zero y) (hy : O.le (K.mul (cN K 10) y) (cN K 3))
    (hx : O.le K.zero x) (hxy : O.le (K.mul (cN K 8) x) (K.mul y y)) (c p e k m D N : Nat)
    (hk : p + (e + e) = 11 + k) (hD : D = m * (8 ^ e * 10 ^ k)) (hN : N = m * (c * 3 ^ k)) :
    O.le (K.mul (cN K D) (K.mul (cN K c) (K.mul (pw K y p) (pw K x e)))) (K.mul (pw K y 11) (cN K N)) := by
  subst hD
  subst hN
  have hQ : K.mul (pw K y p) (K.mul (pw K y e) (pw K y e)) = K.mul (pw K y 11) (pw K y k) := by
    rw [← VRemMaj.pw_add K y e e, ← VRemMaj.pw_add K y p (e + e), hk, VRemMaj.pw_add K y 11 k]
  have c0 := core K O h1 y x hy0 hy hx hxy (pw K y p) (PolyBox.pw_nn K O h1 y hy0 p) e k hQ
    (K.mul (cN K m) (cN K c)) (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 m) (B2Box.cN_nn K O h1 c))
  rw [SU2CharExp.cN_mul K m (8 ^ e * 10 ^ k), SU2CharExp.cN_mul K (8 ^ e) (10 ^ k), SU2CharExp.cN_mul K m (c * 3 ^ k),
    SU2CharExp.cN_mul K c (3 ^ k)]
  refine O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) (O.le_trans _ _ _ c0 (R2aAbs.leq K O _ _ ?_))
  · generalize pw K y p = A
    generalize pw K x e = B
    generalize cN K (8 ^ e) = T
    generalize cN K (10 ^ k) = U
    generalize cN K m = M
    generalize cN K c = C
    lib_ring
  · generalize pw K y 11 = A
    generalize cN K (3 ^ k) = T
    generalize cN K m = M
    generalize cN K c = C
    lib_ring

/-- a term of VRemMaj.evh -/
theorem th (h1 : O.le K.zero K.one) (y x : R) (hy0 : O.le K.zero y) (hy : O.le (K.mul (cN K 10) y) (cN K 3))
    (hx : O.le K.zero x) (hxy : O.le (K.mul (cN K 8) x) (K.mul y y)) (c r e k m D N : Nat)
    (hk : r + (e + e) = k) (hD : D = m * (8 ^ e * 10 ^ k)) (hN : N = m * (c * 3 ^ k)) :
    O.le (K.mul (cN K D) (K.mul (cN K c) (K.mul (K.mul (pw K y 11) (pw K y r)) (pw K x e)))) (K.mul (pw K y 11) (cN K N)) := by
  subst hD
  subst hN
  have hQ : K.mul (K.mul (pw K y 11) (pw K y r)) (K.mul (pw K y e) (pw K y e)) = K.mul (pw K y 11) (pw K y k) := by
    rw [← VRemMaj.pw_add K y e e, ← hk, VRemMaj.pw_add K y r (e + e)]
    generalize pw K y 11 = A
    generalize pw K y r = B
    generalize pw K y (e + e) = C
    lib_ring
  have c0 := core K O h1 y x hy0 hy hx hxy (K.mul (pw K y 11) (pw K y r))
    (O.mul_nonneg _ _ (PolyBox.pw_nn K O h1 y hy0 11) (PolyBox.pw_nn K O h1 y hy0 r)) e k hQ
    (K.mul (cN K m) (cN K c)) (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 m) (B2Box.cN_nn K O h1 c))
  rw [SU2CharExp.cN_mul K m (8 ^ e * 10 ^ k), SU2CharExp.cN_mul K (8 ^ e) (10 ^ k), SU2CharExp.cN_mul K m (c * 3 ^ k),
    SU2CharExp.cN_mul K c (3 ^ k)]
  refine O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) (O.le_trans _ _ _ c0 (R2aAbs.leq K O _ _ ?_))
  · generalize K.mul (pw K y 11) (pw K y r) = A
    generalize pw K x e = B
    generalize cN K (8 ^ e) = T
    generalize cN K (10 ^ k) = U
    generalize cN K m = M
    generalize cN K c = C
    lib_ring
  · generalize pw K y 11 = A
    generalize cN K (3 ^ k) = T
    generalize cN K m = M
    generalize cN K c = C
    lib_ring

theorem add_step (D t r Y A B : R) (h1 : O.le (K.mul D t) (K.mul Y A)) (h2 : O.le (K.mul D r) (K.mul Y B)) :
    O.le (K.mul D (K.add t r)) (K.mul Y (K.add A B)) :=
  O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring))
    (O.le_trans _ _ _ (O.add_le_add _ _ _ _ h1 h2) (R2aAbs.leq K O _ _ (by lib_ring)))

theorem zero_step (D Y : R) : O.le (K.mul D K.zero) (K.mul Y K.zero) := R2aAbs.leq K O _ _ (by lib_ring)

end VMonoY

#print axioms VMonoY.yk
#print axioms VMonoY.xe
#print axioms VMonoY.core
#print axioms VMonoY.tl
#print axioms VMonoY.th
#print axioms VMonoY.add_step
#print axioms VMonoY.zero_step
