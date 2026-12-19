/-
  ym/VMonoB — T45, W-pos single-ball route (W2a): term-wise bounds for sums of monomials b^i·x^j when
  0 ≤ b ≤ 2s and s·s ≤ 3x (so b·b ≤ 12x):
      b2_le      b·b ≤ 12·x
      pwm        0 ≤ a ≤ a'  ⇒  a^n ≤ a'^n            (LibRing.pw)
      ev_le      b^(2k)   ≤ (12x)^k
      od_le      b^(2k+1) ≤ 2s·(12x)^k
      tvE_le     Σ c·b^(2k)·x^j   ≤ Σ c·(12x)^k·x^j        (lists of (c, k, j))
      tvO_le     Σ c·b^(2k+1)·x^j ≤ Σ c·2s·(12x)^k·x^j
  Lean 4 core only, no axioms.
-/
import ym.PolyBox
import ym.B3Box
import ym.VQLow

namespace VMonoB

open DetChain LibRing SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : YMChain.ORing K)

def tvE (b x : R) : List (Nat × Nat × Nat) → R
  | [] => K.zero
  | (c, k, j) :: t => K.add (K.mul (cN K c) (K.mul (pw K b (2 * k)) (pw K x j))) (tvE b x t)

def tvO (b x : R) : List (Nat × Nat × Nat) → R
  | [] => K.zero
  | (c, k, j) :: t => K.add (K.mul (cN K c) (K.mul (pw K b (2 * k + 1)) (pw K x j))) (tvO b x t)

def bdE (x : R) : List (Nat × Nat × Nat) → R
  | [] => K.zero
  | (c, k, j) :: t => K.add (K.mul (cN K c) (K.mul (pw K (K.mul (cN K 12) x) k) (pw K x j))) (bdE x t)

def bdO (s x : R) : List (Nat × Nat × Nat) → R
  | [] => K.zero
  | (c, k, j) :: t =>
    K.add (K.mul (cN K c) (K.mul (K.mul (K.mul (cN K 2) s) (pw K (K.mul (cN K 12) x) k)) (pw K x j))) (bdO s x t)

theorem pwm (h1 : O.le K.zero K.one) (a a' : R) (ha : O.le K.zero a) (haa : O.le a a') :
    ∀ n, O.le (pw K a n) (pw K a' n)
  | 0 => O.le_refl _
  | n + 1 => B3Box.mul_mono K O _ _ _ _ (PolyBox.pw_nn K O h1 a ha n) ha (pwm h1 a a' ha haa n) haa

theorem b2_le (h1 : O.le K.zero K.one) (b s x : R) (hb0 : O.le K.zero b) (hb : O.le b (K.mul (cN K 2) s))
    (hs : O.le (K.mul s s) (K.mul (cN K 3) x)) : O.le (K.mul b b) (K.mul (cN K 12) x) := by
  have t1 := B3Box.mul_mono K O _ _ _ _ hb0 hb0 hb hb
  have e1 : K.mul (K.mul (cN K 2) s) (K.mul (cN K 2) s) = K.mul (K.mul s s) (cN K 4) := by
    unfold SU2Char.cN
    ring_z
  rw [e1] at t1
  have t2 := O.mul_le_mul_right _ _ _ hs (SU2CharExp.cN_nn K O h1 4)
  have e2 : K.mul (K.mul (cN K 3) x) (cN K 4) = K.mul (cN K 12) x := by
    unfold SU2Char.cN
    ring_z
  rw [e2] at t2
  exact O.le_trans _ _ _ t1 t2

theorem pw2 (b : R) : pw K b 2 = K.mul b b := by
  show K.mul (K.mul K.one b) b = K.mul b b
  lib_ring

theorem ev_le (h1 : O.le K.zero K.one) (b s x : R) (hb0 : O.le K.zero b) (hb : O.le b (K.mul (cN K 2) s))
    (hs : O.le (K.mul s s) (K.mul (cN K 3) x)) (k : Nat) :
    O.le (pw K b (2 * k)) (pw K (K.mul (cN K 12) x) k) := by
  rw [← VQLow.pw_pow K b 2 k]
  have hb2 : O.le (pw K b 2) (K.mul (cN K 12) x) := by
    rw [pw2 K b]; exact b2_le K O h1 b s x hb0 hb hs
  exact pwm K O h1 _ _ (PolyBox.pw_nn K O h1 b hb0 2) hb2 k

theorem od_le (h1 : O.le K.zero K.one) (b s x : R) (hb0 : O.le K.zero b) (hb : O.le b (K.mul (cN K 2) s))
    (hs : O.le (K.mul s s) (K.mul (cN K 3) x)) (k : Nat) :
    O.le (pw K b (2 * k + 1)) (K.mul (K.mul (cN K 2) s) (pw K (K.mul (cN K 12) x) k)) := by
  have t := B3Box.mul_mono K O _ _ _ _ (PolyBox.pw_nn K O h1 b hb0 (2 * k)) hb0 (ev_le K O h1 b s x hb0 hb hs k) hb
  have e : K.mul (pw K (K.mul (cN K 12) x) k) (K.mul (cN K 2) s)
      = K.mul (K.mul (cN K 2) s) (pw K (K.mul (cN K 12) x) k) := K.mul_comm _ _
  rw [e] at t
  exact t

theorem cmul (h1 : O.le K.zero K.one) (c : Nat) (a a' y : R) (hy : O.le K.zero y) (h : O.le a a') :
    O.le (K.mul (cN K c) (K.mul a y)) (K.mul (cN K c) (K.mul a' y)) := by
  have t := O.mul_le_mul_right _ _ _ (O.mul_le_mul_right _ _ _ h hy) (SU2CharExp.cN_nn K O h1 c)
  rw [K.mul_comm (K.mul a y), K.mul_comm (K.mul a' y)] at t
  exact t

theorem tvE_le (h1 : O.le K.zero K.one) (b s x : R) (hb0 : O.le K.zero b) (hb : O.le b (K.mul (cN K 2) s))
    (hs : O.le (K.mul s s) (K.mul (cN K 3) x)) (hx : O.le K.zero x) :
    ∀ L, O.le (tvE K b x L) (bdE K x L)
  | [] => O.le_refl _
  | (c, k, j) :: t => O.add_le_add _ _ _ _
      (cmul K O h1 c _ _ _ (PolyBox.pw_nn K O h1 x hx j) (ev_le K O h1 b s x hb0 hb hs k))
      (tvE_le h1 b s x hb0 hb hs hx t)

theorem tvO_le (h1 : O.le K.zero K.one) (b s x : R) (hb0 : O.le K.zero b) (hb : O.le b (K.mul (cN K 2) s))
    (hs : O.le (K.mul s s) (K.mul (cN K 3) x)) (hx : O.le K.zero x) :
    ∀ L, O.le (tvO K b x L) (bdO K s x L)
  | [] => O.le_refl _
  | (c, k, j) :: t => by
    have h := cmul K O h1 c _ _ _ (PolyBox.pw_nn K O h1 x hx j) (od_le K O h1 b s x hb0 hb hs k)
    exact O.add_le_add _ _ _ _ h (tvO_le h1 b s x hb0 hb hs hx t)

end VMonoB

#print axioms VMonoB.pwm
#print axioms VMonoB.b2_le
#print axioms VMonoB.ev_le
#print axioms VMonoB.od_le
#print axioms VMonoB.tvE_le
#print axioms VMonoB.tvO_le
