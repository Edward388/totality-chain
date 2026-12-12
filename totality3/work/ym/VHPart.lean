/-
  ym/VHPart — T45, G56e-4b5f (a), large L, pair route (4b5f-6e, step e2): the h-part of a pair is nonnegative.
  With f_m(d) = (m² − d²)·Z^{d²}, D_m = f_m(a) − f_m(a+1) and q = Z^{4M+4}, for every M = a + x ≥ a and 0 ≤ Z ≤ 1:
      hpart_nonneg   0 ≤ D_M − q·D_{M+2}
  Proof: with P = Z^{a²}, p = Z^{2a+1}, n = 2a+1, n + d = 4M+4,
      D_M − q·D_{M+2} = P·[(1 − p)(M² − a²)(1 − q) + n·p·(1 − q) − (4M+4)·q·(1 − p)],
  and 1 − Z^k = (1 − Z)·G_k (one_sub_pw) turns the last two terms into (1 − Z)·[n·Z^n·G_{n+d} − (n+d)·Z^{n+d}·G_n] ≥ 0
  (VHx0.shift_cmp).
  Lean 4 core only, no axioms.
-/
import ym.VHx0

namespace VHPart

open YMChain SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem le_sub (a b : R) (h : O.le b a) : O.le K.zero (K.add a (K.neg b)) := by
  have := O.add_le_add _ _ _ _ h (O.le_refl (K.neg b))
  rw [show K.add b (K.neg b) = K.zero by lib_ring] at this; exact this

/-- 1 − Z^k = (1 − Z)·G_k -/
theorem one_sub_pw (Z : R) : ∀ k,
    K.add K.one (K.neg (LibRing.pw K Z k)) = K.mul (K.add K.one (K.neg Z)) (VHx0.G K Z k)
  | 0 => by show K.add K.one (K.neg K.one) = K.mul (K.add K.one (K.neg Z)) K.zero; lib_ring
  | k + 1 => by
    show K.add K.one (K.neg (K.mul (LibRing.pw K Z k) Z))
      = K.mul (K.add K.one (K.neg Z)) (K.add (VHx0.G K Z k) (LibRing.pw K Z k))
    have ih := one_sub_pw Z k
    have e : K.mul (K.add K.one (K.neg Z)) (K.add (VHx0.G K Z k) (LibRing.pw K Z k))
        = K.add (K.mul (K.add K.one (K.neg Z)) (VHx0.G K Z k)) (K.mul (K.add K.one (K.neg Z)) (LibRing.pw K Z k)) := by
      generalize VHx0.G K Z k = g; generalize LibRing.pw K Z k = w; lib_ring
    rw [e, ← ih]; generalize LibRing.pw K Z k = w; lib_ring

/-- the algebraic core, with all powers and counts as atoms -/
theorem core (P p q Z Gn Gq cx cn cq : R) (hP : O.le K.zero P) (hp : O.le p K.one) (hq : O.le q K.one)
    (hcx : O.le K.zero cx) (hZ1 : O.le Z K.one)
    (e1 : K.add K.one (K.neg p) = K.mul (K.add K.one (K.neg Z)) Gn)
    (e2 : K.add K.one (K.neg q) = K.mul (K.add K.one (K.neg Z)) Gq)
    (sc : O.le (K.mul cq (K.mul q Gn)) (K.mul cn (K.mul p Gq))) :
    O.le K.zero (K.mul P (K.add (K.mul (K.mul (K.add K.one (K.neg p)) cx) (K.add K.one (K.neg q)))
      (K.add (K.mul cn (K.mul p (K.add K.one (K.neg q)))) (K.neg (K.mul cq (K.mul q (K.add K.one (K.neg p)))))))) := by
  have hp1 := le_sub K O K.one p hp
  have hq1 := le_sub K O K.one q hq
  have hz := le_sub K O K.one Z hZ1
  have t1 := O.mul_nonneg _ _ (O.mul_nonneg _ _ hp1 hcx) hq1
  have t2 : O.le K.zero (K.add (K.mul cn (K.mul p (K.add K.one (K.neg q))))
      (K.neg (K.mul cq (K.mul q (K.add K.one (K.neg p)))))) := by
    rw [e1, e2]
    have m := O.mul_nonneg _ _ hz (le_sub K O _ _ sc)
    exact O.le_trans _ _ _ m (R2aAbs.leq K O _ _ (by lib_ring))
  have s := O.add_le_add _ _ _ _ t1 t2
  exact O.mul_nonneg _ _ hP (O.le_trans _ _ _ (R2aAbs.leq K O K.zero (K.add K.zero K.zero) (by lib_ring)) s)

/-- f_m(d) = (m² − d²)·Z^{d²} -/
def f (Z : R) (m d : Nat) : R :=
  K.mul (K.add (cN K (m * m)) (K.neg (cN K (d * d)))) (LibRing.pw K Z (d * d))

/-- D_m = f_m(a) − f_m(a+1) -/
def D (Z : R) (m a : Nat) : R := K.add (f K Z m a) (K.neg (f K Z m (a + 1)))

/-- **the h-part of a pair is nonnegative**: 0 ≤ D_M − Z^{4M+4}·D_{M+2} for M = a + x -/
theorem hpart_nonneg (h1 : O.le K.zero K.one) (Z : R) (hZ0 : O.le K.zero Z) (hZ1 : O.le Z K.one) (a x : Nat) :
    O.le K.zero (K.add (D K Z (a + x) a) (K.neg (K.mul (LibRing.pw K Z (4 * (a + x) + 4)) (D K Z (a + x + 2) a)))) := by
  have sc := VHx0.shift_cmp K O h1 Z hZ0 hZ1 (2 * a + 1) (4 * x + 2 * a + 3)
  have hc := core K O (LibRing.pw K Z (a * a)) (LibRing.pw K Z (2 * a + 1))
    (LibRing.pw K Z (2 * a + 1 + (4 * x + 2 * a + 3))) Z (VHx0.G K Z (2 * a + 1))
    (VHx0.G K Z (2 * a + 1 + (4 * x + 2 * a + 3))) (cN K (x * (2 * a + x))) (cN K (2 * a + 1))
    (cN K (2 * a + 1 + (4 * x + 2 * a + 3)))
    (VHx0.pw_unit K O h1 Z hZ0 hZ1 (a * a)).1 (VHx0.pw_unit K O h1 Z hZ0 hZ1 (2 * a + 1)).2
    (VHx0.pw_unit K O h1 Z hZ0 hZ1 (2 * a + 1 + (4 * x + 2 * a + 3))).2
    (SU2CharExp.cN_nn K O h1 _) hZ1 (one_sub_pw K Z _) (one_sub_pw K Z _) sc
  unfold D f
  rw [show (a + x) * (a + x) = a * a + x * (2 * a + x) by lib_nat,
      show (a + x + 2) * (a + x + 2) = a * a + x * (2 * a + x) + (2 * a + 1 + (4 * x + 2 * a + 3)) by lib_nat,
      show (a + 1) * (a + 1) = a * a + (2 * a + 1) by lib_nat,
      show 4 * (a + x) + 4 = 2 * a + 1 + (4 * x + 2 * a + 3) by lib_nat]
  rw [SU2Char.cN_add K (a * a + x * (2 * a + x)) (2 * a + 1 + (4 * x + 2 * a + 3)),
      SU2Char.cN_add K (a * a) (x * (2 * a + x)), SU2Char.cN_add K (a * a) (2 * a + 1),
      VQLow.pw_add K Z (a * a) (2 * a + 1)]
  refine O.le_trans _ _ _ hc (R2aAbs.leq K O _ _ ?_)
  generalize cN K (a * a) = c
  generalize cN K (x * (2 * a + x)) = cx
  generalize cN K (2 * a + 1) = cn
  generalize cN K (2 * a + 1 + (4 * x + 2 * a + 3)) = cq
  generalize LibRing.pw K Z (a * a) = P
  generalize LibRing.pw K Z (2 * a + 1) = p
  generalize LibRing.pw K Z (2 * a + 1 + (4 * x + 2 * a + 3)) = q
  lib_ring

end VHPart

#print axioms VHPart.le_sub
#print axioms VHPart.one_sub_pw
#print axioms VHPart.core
#print axioms VHPart.hpart_nonneg
