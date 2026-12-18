/-
  ym/VMonoS — T45, W-pos, pair route, region I-b: the monomial bounds of ym/VMonoY with a free target power n,
  on the wedge 0 ≤ 10y ≤ 3, 0 ≤ 8x ≤ y² (y = 1 − w): a monomial y^p x^e with p + 2e = n + k is at most
  y^n · (3/10)^k / 8^e.  With n = 11 + K the remainder sums of region I-b get the factor y^K = (1 − w)^K:
    core    the common step
    tl      D·(c·y^p·x^e) ≤ y^n·N              for p + 2e = n + k, D = m·8^e·10^k, N = m·c·3^k
    th      D·(c·y^11·y^r·x^e) ≤ y^n·N         for 11 + r + 2e = n + k
  Lean 4 core only, no axioms.
-/
import ym.VMonoY

namespace VMonoS

open DetChain LibRing SU2Char

variable {R : Type} (K : CRing R) (O : YMChain.ORing K)

theorem core (n : Nat) (h1 : O.le K.zero K.one) (y x : R) (hy0 : O.le K.zero y) (hy : O.le (K.mul (cN K 10) y) (cN K 3))
    (hx : O.le K.zero x) (hxy : O.le (K.mul (cN K 8) x) (K.mul y y)) (P : R) (hP : O.le K.zero P) (e k : Nat)
    (hQ : K.mul P (K.mul (pw K y e) (pw K y e)) = K.mul (pw K y n) (pw K y k)) (mc : R) (hmc : O.le K.zero mc) :
    O.le (K.mul (K.mul (cN K (8 ^ e)) (pw K x e)) (K.mul mc (K.mul (cN K (10 ^ k)) P)))
      (K.mul (pw K y n) (K.mul mc (cN K (3 ^ k)))) := by
  have X := VMonoY.xe K O h1 y x hx hxy e
  have Y := VMonoY.yk K O h1 y hy0 hy k
  have n10 := B2Box.cN_nn K O h1 (10 ^ k)
  have s1 := O.mul_le_mul_right _ _ (K.mul mc (K.mul (cN K (10 ^ k)) P)) X (O.mul_nonneg _ _ hmc (O.mul_nonneg _ _ n10 hP))
  have y11 := PolyBox.pw_nn K O h1 y hy0 n
  have s2 := O.mul_le_mul_right _ _ (K.mul mc (pw K y n)) Y (O.mul_nonneg _ _ hmc y11)
  refine O.le_trans _ _ _ s1 (O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) (O.le_trans _ _ _ s2 (R2aAbs.leq K O _ _ ?_)))
  · have e1 : K.mul (K.mul (pw K y e) (pw K y e)) (K.mul mc (K.mul (cN K (10 ^ k)) P)) =
        K.mul (K.mul P (K.mul (pw K y e) (pw K y e))) (K.mul mc (cN K (10 ^ k))) := by
      generalize K.mul (pw K y e) (pw K y e) = B
      generalize cN K (10 ^ k) = T
      lib_ring
    rw [e1, hQ]
    generalize pw K y n = A
    generalize pw K y k = B
    generalize cN K (10 ^ k) = T
    lib_ring
  · generalize pw K y n = A
    generalize cN K (3 ^ k) = T
    lib_ring

/-- a term of VRemMaj.evl -/
theorem tl (n : Nat) (h1 : O.le K.zero K.one) (y x : R) (hy0 : O.le K.zero y) (hy : O.le (K.mul (cN K 10) y) (cN K 3))
    (hx : O.le K.zero x) (hxy : O.le (K.mul (cN K 8) x) (K.mul y y)) (c p e k m D N : Nat)
    (hk : p + (e + e) = n + k) (hD : D = m * (8 ^ e * 10 ^ k)) (hN : N = m * (c * 3 ^ k)) :
    O.le (K.mul (cN K D) (K.mul (cN K c) (K.mul (pw K y p) (pw K x e)))) (K.mul (pw K y n) (cN K N)) := by
  subst hD
  subst hN
  have hQ : K.mul (pw K y p) (K.mul (pw K y e) (pw K y e)) = K.mul (pw K y n) (pw K y k) := by
    rw [← VRemMaj.pw_add K y e e, ← VRemMaj.pw_add K y p (e + e), hk, VRemMaj.pw_add K y n k]
  have c0 := core K O n h1 y x hy0 hy hx hxy (pw K y p) (PolyBox.pw_nn K O h1 y hy0 p) e k hQ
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
  · generalize pw K y n = A
    generalize cN K (3 ^ k) = T
    generalize cN K m = M
    generalize cN K c = C
    lib_ring

/-- a term of VRemMaj.evh -/
theorem th (n : Nat) (h1 : O.le K.zero K.one) (y x : R) (hy0 : O.le K.zero y) (hy : O.le (K.mul (cN K 10) y) (cN K 3))
    (hx : O.le K.zero x) (hxy : O.le (K.mul (cN K 8) x) (K.mul y y)) (c r e k m D N : Nat)
    (hk : 11 + (r + (e + e)) = n + k) (hD : D = m * (8 ^ e * 10 ^ k)) (hN : N = m * (c * 3 ^ k)) :
    O.le (K.mul (cN K D) (K.mul (cN K c) (K.mul (K.mul (pw K y 11) (pw K y r)) (pw K x e)))) (K.mul (pw K y n) (cN K N)) := by
  subst hD
  subst hN
  have hQ : K.mul (K.mul (pw K y 11) (pw K y r)) (K.mul (pw K y e) (pw K y e)) = K.mul (pw K y n) (pw K y k) := by
    rw [← VRemMaj.pw_add K y e e]
    have a : K.mul (K.mul (pw K y 11) (pw K y r)) (pw K y (e + e)) = K.mul (pw K y 11) (K.mul (pw K y r) (pw K y (e + e))) := by
      generalize pw K y 11 = A
      generalize pw K y r = B
      generalize pw K y (e + e) = C
      lib_ring
    rw [a, ← VRemMaj.pw_add K y r (e + e), ← VRemMaj.pw_add K y 11 (r + (e + e)), hk, VRemMaj.pw_add K y n k]
  have c0 := core K O n h1 y x hy0 hy hx hxy (K.mul (pw K y 11) (pw K y r))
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
  · generalize pw K y n = A
    generalize cN K (3 ^ k) = T
    generalize cN K m = M
    generalize cN K c = C
    lib_ring

end VMonoS

#print axioms VMonoS.core
#print axioms VMonoS.tl
#print axioms VMonoS.th
