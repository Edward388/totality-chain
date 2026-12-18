/-
  ym/VRemMaj — T45, W-pos, pair route, step e9a: replacing y = 1 − w by u = a·x in a polynomial with nonnegative
  coefficients, when 41u ≤ 25y and y ≤ 2u.  Low terms (c, s, p, e) with s + p = 11 stand for c·y^p·x^e, high terms
  (c, q, e) for c·y^(11+q)·x^e:
    low1     (41u)^11·y^p ≤ y^11·(25^s·(41u)^p)          (s + p = 11)
    high1    (41u)^11·y^(11+q) ≤ y^11·((41u)^11·(2u)^q)
    maj      (41u)^11·ev L ≤ y^11·mj L
    combine  the three remainder sums with weights γ_d, after cancelling (41u)^11·y^11
  Lean 4 core only, no axioms.
-/
import ym.B2Box
import ym.PolyBox
import ym.PolyMono
import ym.HeatGoodL
import ym.SU2CharExp
import ym.RingZ

namespace VRemMaj

open DetChain LibRing SU2Char

abbrev LL := List (Nat × Nat × Nat × Nat)
abbrev LH := List (Nat × Nat × Nat)

variable {R : Type} (K : CRing R)

def evl (y x : R) : LL → R
  | [] => K.zero
  | a :: r => K.add (K.mul (cN K a.1) (K.mul (pw K y a.2.2.1) (pw K x a.2.2.2))) (evl y x r)

def evh (y x : R) : LH → R
  | [] => K.zero
  | a :: r => K.add (K.mul (cN K a.1) (K.mul (K.mul (pw K y 11) (pw K y a.2.1)) (pw K x a.2.2))) (evh y x r)

/-- 41·u and 2·u -/
def u41 (u : R) : R := K.mul (cN K 41) u

def mjl (u x : R) : LL → R
  | [] => K.zero
  | a :: r => K.add (K.mul (cN K a.1) (K.mul (K.mul (cN K (25 ^ a.2.1)) (pw K (u41 K u) a.2.2.1)) (pw K x a.2.2.2))) (mjl u x r)

def mjh (u x : R) : LH → R
  | [] => K.zero
  | a :: r => K.add (K.mul (cN K a.1) (K.mul (K.mul (pw K (u41 K u) 11) (pw K (K.add u u) a.2.1)) (pw K x a.2.2))) (mjh u x r)

/-! ## the same sums as ring expressions (variables 0, 1) -/

def evlE : LL → E
  | [] => .zero
  | a :: r => .add (.mul (.const (Int.ofNat a.1)) (.mul (.pow (.var 0) a.2.2.1) (.pow (.var 1) a.2.2.2))) (evlE r)

def evhE : LH → E
  | [] => .zero
  | a :: r => .add (.mul (.const (Int.ofNat a.1)) (.mul (.mul (.pow (.var 0) 11) (.pow (.var 0) a.2.1)) (.pow (.var 1) a.2.2))) (evhE r)

def mjlE : LL → E
  | [] => .zero
  | a :: r => .add (.mul (.const (Int.ofNat a.1)) (.mul (.mul (.const (Int.ofNat (25 ^ a.2.1)))
      (.pow (.mul (.const (Int.ofNat 41)) (.var 0)) a.2.2.1)) (.pow (.var 1) a.2.2.2))) (mjlE r)

def mjhE : LH → E
  | [] => .zero
  | a :: r => .add (.mul (.const (Int.ofNat a.1)) (.mul (.mul (.pow (.mul (.const (Int.ofNat 41)) (.var 0)) 11)
      (.pow (.add (.var 0) (.var 0)) a.2.1)) (.pow (.var 1) a.2.2))) (mjhE r)

theorem eval_evlE (ρ : Nat → R) : ∀ l, eval K ρ (evlE l) = evl K (ρ 0) (ρ 1) l
  | [] => rfl
  | a :: r => by
    show K.add _ (eval K ρ (evlE r)) = K.add _ (evl K (ρ 0) (ρ 1) r)
    rw [eval_evlE ρ r]
    rfl

theorem eval_evhE (ρ : Nat → R) : ∀ l, eval K ρ (evhE l) = evh K (ρ 0) (ρ 1) l
  | [] => rfl
  | a :: r => by
    show K.add _ (eval K ρ (evhE r)) = K.add _ (evh K (ρ 0) (ρ 1) r)
    rw [eval_evhE ρ r]
    rfl

theorem eval_mjlE (ρ : Nat → R) : ∀ l, eval K ρ (mjlE l) = mjl K (ρ 0) (ρ 1) l
  | [] => rfl
  | a :: r => by
    show K.add _ (eval K ρ (mjlE r)) = K.add _ (mjl K (ρ 0) (ρ 1) r)
    rw [eval_mjlE ρ r]
    rfl

theorem eval_mjhE (ρ : Nat → R) : ∀ l, eval K ρ (mjhE l) = mjh K (ρ 0) (ρ 1) l
  | [] => rfl
  | a :: r => by
    show K.add _ (eval K ρ (mjhE r)) = K.add _ (mjh K (ρ 0) (ρ 1) r)
    rw [eval_mjhE ρ r]
    rfl

/-! ## powers -/

theorem pw_add (a : R) (m : Nat) : ∀ n, pw K a (m + n) = K.mul (pw K a m) (pw K a n)
  | 0 => by
    show pw K a m = K.mul (pw K a m) K.one
    generalize pw K a m = v
    lib_ring
  | n + 1 => by
    show K.mul (pw K a (m + n)) a = K.mul (pw K a m) (K.mul (pw K a n) a)
    rw [pw_add a m n]
    generalize pw K a m = v
    generalize pw K a n = w
    lib_ring

theorem pw_cN (d : Nat) : ∀ n, pw K (cN K d) n = cN K (d ^ n)
  | 0 => by
    show K.one = K.add K.one K.zero
    lib_ring
  | n + 1 => by
    show K.mul (pw K (cN K d) n) (cN K d) = cN K (d ^ n * d)
    rw [pw_cN d n, SU2CharExp.cN_mul K (d ^ n) d]

variable (O : YMChain.ORing K)

theorem pw_le (h1 : O.le K.zero K.one) (a b : R) (ha : O.le K.zero a) (h : O.le a b) : ∀ n, O.le (pw K a n) (pw K b n)
  | 0 => O.le_refl _
  | n + 1 => by
    have ih := pw_le h1 a b ha h n
    exact O.le_trans _ _ _ (O.mul_le_mul_right _ _ a ih ha)
      (PolyMono.mul_le_left K O _ _ _ (PolyBox.pw_nn K O h1 b (O.le_trans _ _ _ ha h) n) h)

theorem low1 (h1 : O.le K.zero K.one) (u y : R) (hu : O.le K.zero u) (hy0 : O.le K.zero y)
    (hl : O.le (u41 K u) (K.mul (cN K 25) y)) (s p : Nat) (e : p + s = 11) :
    O.le (K.mul (pw K (u41 K u) 11) (pw K y p)) (K.mul (pw K y 11) (K.mul (cN K (25 ^ s)) (pw K (u41 K u) p))) := by
  have v0 : O.le K.zero (u41 K u) := O.mul_nonneg _ _ (B2Box.cN_nn K O h1 41) hu
  have a := pw_le K O h1 _ _ v0 hl s
  rw [PolyBox.pw_mul K (cN K 25) y s, pw_cN K 25 s] at a
  have hy : O.le K.zero (K.mul (pw K (u41 K u) p) (pw K y p)) :=
    O.mul_nonneg _ _ (PolyBox.pw_nn K O h1 _ v0 p) (PolyBox.pw_nn K O h1 _ hy0 p)
  rw [← e, pw_add K (u41 K u) p s, pw_add K y p s]
  have t := O.mul_le_mul_right _ _ _ a hy
  generalize pw K (u41 K u) p = P at t ⊢
  generalize pw K (u41 K u) s = S at t ⊢
  generalize pw K y p = Y at t ⊢
  generalize pw K y s = W at t ⊢
  generalize cN K (25 ^ s) = c at t ⊢
  have e1 : K.mul S (K.mul P Y) = K.mul (K.mul P S) Y := by lib_ring
  have e2 : K.mul (K.mul c W) (K.mul P Y) = K.mul (K.mul Y W) (K.mul c P) := by lib_ring
  rw [e1, e2] at t
  exact t

theorem high1 (h1 : O.le K.zero K.one) (u y : R) (hu : O.le K.zero u) (hy0 : O.le K.zero y) (hh : O.le y (K.add u u)) (q : Nat) :
    O.le (K.mul (pw K (u41 K u) 11) (K.mul (pw K y 11) (pw K y q)))
      (K.mul (pw K y 11) (K.mul (pw K (u41 K u) 11) (pw K (K.add u u) q))) := by
  have v0 : O.le K.zero (u41 K u) := O.mul_nonneg _ _ (B2Box.cN_nn K O h1 41) hu
  have a := pw_le K O h1 _ _ hy0 hh q
  have t := O.mul_le_mul_right _ _ _ a (O.mul_nonneg _ _ (PolyBox.pw_nn K O h1 _ v0 11) (PolyBox.pw_nn K O h1 _ hy0 11))
  generalize pw K (u41 K u) 11 = P at t ⊢
  generalize pw K y 11 = Y at t ⊢
  generalize pw K y q = A at t ⊢
  generalize pw K (K.add u u) q = B at t ⊢
  have e1 : K.mul A (K.mul P Y) = K.mul P (K.mul Y A) := by lib_ring
  have e2 : K.mul B (K.mul P Y) = K.mul Y (K.mul P B) := by lib_ring
  rw [e1, e2] at t
  exact t

/-- the exponents of the low list are consistent -/
def okl : LL → Bool
  | [] => true
  | a :: r => Nat.beq (a.2.2.1 + a.2.1) 11 && okl r

/-- one monomial: G·A ≤ Y·B, 0 ≤ c, 0 ≤ X  ⇒  G·(c·(A·X)) ≤ Y·(c·(B·X)) -/
theorem mono1 (G Y A B c X : R) (hc : O.le K.zero c) (hX : O.le K.zero X) (h : O.le (K.mul G A) (K.mul Y B)) :
    O.le (K.mul G (K.mul c (K.mul A X))) (K.mul Y (K.mul c (K.mul B X))) := by
  have t := O.mul_le_mul_right _ _ (K.mul c X) h (O.mul_nonneg _ _ hc hX)
  have e1 : K.mul (K.mul G A) (K.mul c X) = K.mul G (K.mul c (K.mul A X)) := by lib_ring
  have e2 : K.mul (K.mul Y B) (K.mul c X) = K.mul Y (K.mul c (K.mul B X)) := by lib_ring
  rw [e1, e2] at t
  exact t

theorem add1 (G Y a b a' b' : R) (h : O.le (K.mul G a) (K.mul Y a')) (h' : O.le (K.mul G b) (K.mul Y b')) :
    O.le (K.mul G (K.add a b)) (K.mul Y (K.add a' b')) := by
  have t := O.add_le_add _ _ _ _ h h'
  have e1 : K.add (K.mul G a) (K.mul G b) = K.mul G (K.add a b) := by lib_ring
  have e2 : K.add (K.mul Y a') (K.mul Y b') = K.mul Y (K.add a' b') := by lib_ring
  rw [e1, e2] at t
  exact t

theorem zero1 (G Y : R) : O.le (K.mul G K.zero) (K.mul Y K.zero) := by
  have e1 : K.mul G K.zero = K.zero := by lib_ring
  have e2 : K.mul Y K.zero = K.zero := by lib_ring
  rw [e1, e2]
  exact O.le_refl _

theorem majl (h1 : O.le K.zero K.one) (u x y : R) (hu : O.le K.zero u) (hx : O.le K.zero x) (hy0 : O.le K.zero y)
    (hl : O.le (u41 K u) (K.mul (cN K 25) y)) : ∀ l, okl l = true →
    O.le (K.mul (pw K (u41 K u) 11) (evl K y x l)) (K.mul (pw K y 11) (mjl K u x l))
  | [], _ => zero1 K O _ _
  | a :: r, h =>
    add1 K O _ _ _ _ _ _ (mono1 K O _ _ _ _ _ _ (B2Box.cN_nn K O h1 a.1) (PolyBox.pw_nn K O h1 x hx a.2.2.2)
      (low1 K O h1 u y hu hy0 hl a.2.1 a.2.2.1 (Nat.eq_of_beq_eq_true (RingZ.and_l h))))
      (majl h1 u x y hu hx hy0 hl r (RingZ.and_r h))

theorem majh (h1 : O.le K.zero K.one) (u x y : R) (hu : O.le K.zero u) (hx : O.le K.zero x) (hy0 : O.le K.zero y)
    (hh : O.le y (K.add u u)) : ∀ l,
    O.le (K.mul (pw K (u41 K u) 11) (evh K y x l)) (K.mul (pw K y 11) (mjh K u x l))
  | [] => zero1 K O _ _
  | a :: r =>
    add1 K O _ _ _ _ _ _ (mono1 K O _ _ _ _ _ _ (B2Box.cN_nn K O h1 a.1) (PolyBox.pw_nn K O h1 x hx a.2.2)
      (high1 K O h1 u y hu hy0 hh a.2.1)) (majh h1 u x y hu hx hy0 hh r)

/-- **the replacement y → u** -/
theorem maj (h1 : O.le K.zero K.one) (u x y : R) (hu : O.le K.zero u) (hx : O.le K.zero x) (hy0 : O.le K.zero y)
    (hl : O.le (u41 K u) (K.mul (cN K 25) y)) (hh : O.le y (K.add u u)) (l : LL) (m : LH) (ok : okl l = true) :
    O.le (K.mul (pw K (u41 K u) 11) (K.add (evl K y x l) (evh K y x m)))
      (K.mul (pw K y 11) (K.add (mjl K u x l) (mjh K u x m))) :=
  add1 K O _ _ _ _ _ _ (majl K O h1 u x y hu hx hy0 hl l ok) (majh K O h1 u x y hu hx hy0 hh m)

/-- weighted step: Y·r ≤ e and G·e ≤ Y·m give G·Y·(γ·r) ≤ Y·(γ·m) -/
theorem wstep (G Y r e m γ : R) (hG : O.le K.zero G) (hγ : O.le K.zero γ) (h : O.le (K.mul Y r) e)
    (h' : O.le (K.mul G e) (K.mul Y m)) : O.le (K.mul (K.mul G Y) (K.mul γ r)) (K.mul Y (K.mul γ m)) := by
  have t := O.le_trans _ _ _ (PolyMono.mul_le_left K O G _ _ hG h) h'
  have s := PolyMono.mul_le_left K O γ _ _ hγ t
  have e1 : K.mul γ (K.mul G (K.mul Y r)) = K.mul (K.mul G Y) (K.mul γ r) := by lib_ring
  have e2 : K.mul γ (K.mul Y m) = K.mul Y (K.mul γ m) := by lib_ring
  rw [e1, e2] at s
  exact s

/-- **the three remainder sums together** -/
theorem combine (G Y r0 r1 r2 e0 e1 e2 m0 m1 m2 g0 g1 g2 T : R) (hG : YMChain.Pos K O G) (hY : YMChain.Pos K O Y)
    (p0 : O.le K.zero g0) (p1 : O.le K.zero g1) (p2 : O.le K.zero g2)
    (a0 : O.le (K.mul Y r0) e0) (a1 : O.le (K.mul Y r1) e1) (a2 : O.le (K.mul Y r2) e2)
    (b0 : O.le (K.mul G e0) (K.mul Y m0)) (b1 : O.le (K.mul G e1) (K.mul Y m1)) (b2 : O.le (K.mul G e2) (K.mul Y m2))
    (hT : O.le (K.add (K.mul g0 m0) (K.add (K.mul g1 m1) (K.mul g2 m2))) (K.mul G T)) :
    O.le (K.add (K.mul g0 r0) (K.add (K.mul g1 r1) (K.mul g2 r2))) T := by
  have s := O.add_le_add _ _ _ _ (wstep K O G Y r0 e0 m0 g0 hG.1 p0 a0 b0)
    (O.add_le_add _ _ _ _ (wstep K O G Y r1 e1 m1 g1 hG.1 p1 a1 b1) (wstep K O G Y r2 e2 m2 g2 hG.1 p2 a2 b2))
  have q := PolyMono.mul_le_left K O Y _ _ hY.1 hT
  have pp := B2Box.pos_mul K O _ _ hG hY
  apply O.pos_cancel _ _ (K.mul G Y) pp.1 pp.2
  generalize K.mul g0 r0 = A0 at s ⊢
  generalize K.mul g1 r1 = A1 at s ⊢
  generalize K.mul g2 r2 = A2 at s ⊢
  generalize K.mul g0 m0 = M0 at s q
  generalize K.mul g1 m1 = M1 at s q
  generalize K.mul g2 m2 = M2 at s q
  have f1 : K.mul (K.add A0 (K.add A1 A2)) (K.mul G Y) =
      K.add (K.mul (K.mul G Y) A0) (K.add (K.mul (K.mul G Y) A1) (K.mul (K.mul G Y) A2)) := by lib_ring
  have f2 : K.add (K.mul Y M0) (K.add (K.mul Y M1) (K.mul Y M2)) = K.mul Y (K.add M0 (K.add M1 M2)) := by lib_ring
  have f3 : K.mul Y (K.mul G T) = K.mul T (K.mul G Y) := by lib_ring
  rw [f1]
  rw [f2] at s
  rw [f3] at q
  exact O.le_trans _ _ _ s q

end VRemMaj

#print axioms VRemMaj.eval_evlE
#print axioms VRemMaj.eval_evhE
#print axioms VRemMaj.eval_mjlE
#print axioms VRemMaj.eval_mjhE
#print axioms VRemMaj.low1
#print axioms VRemMaj.high1
#print axioms VRemMaj.maj
#print axioms VRemMaj.combine
