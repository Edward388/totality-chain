/-
  lang/TwistRing — T49 (residue fields of prime degree r, Kummer step): **the twisted group ring K[x]/(x^n − c)**,
  n = m + 1, for any commutative ring K and any c ∈ K. Elements are length-n tuples (lang/GroupRing); the product is the
  cyclic convolution twisted by the carry cocycle: (u ⋆ v)(s) = Σ_a u(a) v(s − a) c^(cr(a, s − a)), where
  cr(a, b) = 1 if a + b ≥ n (as integers) and 0 otherwise.
    cge, cge_le, cge_lt       the indicator [n ≤ s] by structural recursion
    val_cr                    (a + b).val + cr(a,b)·n = a.val + b.val
    cocycle                   cr(x,y) + cr(x+y,z) = cr(y,z) + cr(x,y+z)
    w_cocycle, w_zero         the multiplicative weights c^cr satisfy the same identity; c^cr(0,y) = 1
    tm_comm, tm_one, tm_dist, tm_assoc, tring    the commutative ring K[x]/(x^n − c)
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.GroupRing
import lib.RingTac

namespace TwistRing

open FTAChain ZMod YMChain FiniteRecChain DetChain GroupRing

/-- cge n s = 1 if n ≤ s, else 0. -/
def cge : Nat → Nat → Nat
  | 0, _ => 1
  | _ + 1, 0 => 0
  | n + 1, s + 1 => cge n s

theorem cge_le : ∀ n k, cge n (n + k) = 1
  | 0, _ => rfl
  | n + 1, k => by
    rw [show n + 1 + k = (n + k) + 1 by lib_nat]
    exact cge_le n k

theorem cge_lt : ∀ s k, cge (s + k + 1) s = 0
  | 0, _ => rfl
  | s + 1, k => by
    rw [show s + 1 + k + 1 = (s + k + 1) + 1 by lib_nat]
    exact cge_lt s k

theorem cge_zero_of_lt : ∀ n s, s < n → cge n s = 0
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _ => rfl
  | n + 1, s + 1, h => cge_zero_of_lt n s (Nat.lt_of_succ_lt_succ h)

theorem cge_one_of_le : ∀ n s, n ≤ s → cge n s = 1
  | 0, _, _ => rfl
  | n + 1, 0, h => absurd h (Nat.not_succ_le_zero n)
  | n + 1, s + 1, h => cge_one_of_le n s (Nat.le_of_succ_le_succ h)

theorem add_cancel_right (x y : Nat) : ∀ k, x + k = y + k → x = y
  | 0, h => h
  | k + 1, h => add_cancel_right x y k (Nat.succ.inj h)

variable (m : Nat)

/-- The carry of a + b in ℤ/n. -/
def cr (x y : Zp m) : Nat := cge (m + 1) (x.val + y.val)

theorem lt_two (k : Nat) (x y : Zp m) (hk : x.val + y.val = m + 1 + k) : k < m + 1 :=
  match Nat.lt_or_ge k (m + 1) with
  | Or.inl h => h
  | Or.inr h => absurd (Nat.add_lt_add x.property y.property) (fun hlt => by
      rw [hk] at hlt
      exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.add_le_add_left h (m + 1)) hlt))

theorem val_cr (x y : Zp m) : ((ring m).add x y).val + cr m x y * (m + 1) = x.val + y.val := by
  show md m (x.val + y.val) + cge (m + 1) (x.val + y.val) * (m + 1) = x.val + y.val
  match Nat.lt_or_ge (x.val + y.val) (m + 1) with
  | Or.inl h =>
    have e : cge (m + 1) (x.val + y.val) = 0 := cge_zero_of_lt _ _ h
    rw [md_small m _ h, e]
    lib_nat
  | Or.inr h =>
    match Nat.le.dest h with
    | ⟨k, hk⟩ =>
      have e : cge (m + 1) (x.val + y.val) = 1 := cge_one_of_le _ _ h
      have hl := lt_two m k x y hk.symm
      rw [e, ← hk, show m + 1 + k = k + (m + 1) by lib_nat, md_add_p, md_small m k hl]
      lib_nat

theorem mcancel : ∀ a b : Nat, (m + 1) * a = (m + 1) * b → a = b
  | 0, 0, _ => rfl
  | 0, b + 1, h => by
    have h2 : 0 = ((m + 1) * b + m) + 1 := h
    exact Nat.noConfusion h2
  | a + 1, 0, h => by
    have h2 : ((m + 1) * a + m) + 1 = 0 := h
    exact Nat.noConfusion h2
  | a + 1, b + 1, h => by
    have h2 : (m + 1) * a + (m + 1) = (m + 1) * b + (m + 1) := h
    rw [mcancel a b (add_cancel_right _ _ (m + 1) h2)]

theorem arith (n X Y Z P Q V c1 c2 c3 c4 : Nat) (h1 : P + c1 * n = X + Y) (h2 : V + c2 * n = P + Z)
    (h3 : Q + c3 * n = Y + Z) (h4 : V + c4 * n = X + Q) : n * (c1 + c2) = n * (c3 + c4) := by
  have L : n * (c1 + c2) + (V + (P + Q)) = (X + Y + Z) + (P + Q) := by
    rw [show n * (c1 + c2) + (V + (P + Q)) = (V + c2 * n) + (P + c1 * n) + Q by lib_nat, h2, h1]
    lib_nat
  have R : n * (c3 + c4) + (V + (P + Q)) = (X + Y + Z) + (P + Q) := by
    rw [show n * (c3 + c4) + (V + (P + Q)) = (V + c4 * n) + (Q + c3 * n) + P by lib_nat, h4, h3]
    lib_nat
  exact add_cancel_right _ _ _ (L.trans R.symm)

/-- **The carry cocycle.** -/
theorem cocycle (x y z : Zp m) :
    cr m x y + cr m ((ring m).add x y) z = cr m y z + cr m x ((ring m).add y z) := by
  apply mcancel m
  have h2 := val_cr m ((ring m).add x y) z
  rw [(ring m).add_assoc x y z] at h2
  exact arith (m + 1) _ _ _ _ _ _ _ _ _ _ (val_cr m x y) h2 (val_cr m y z) (val_cr m x ((ring m).add y z))

theorem cr_comm (x y : Zp m) : cr m x y = cr m y x := by
  unfold cr
  rw [Nat.add_comm x.val y.val]

theorem cr_zero (y : Zp m) : cr m (ring m).zero y = 0 := by
  show cge (m + 1) (0 + y.val) = 0
  rw [Nat.zero_add]
  exact cge_zero_of_lt _ _ y.property

section
variable {R : Type} (K : CRing R) (c : R)

theorem pw_add (x : R) (a : Nat) : ∀ b, Frobenius.pw K x (a + b) = K.mul (Frobenius.pw K x a) (Frobenius.pw K x b)
  | 0 => by
    show Frobenius.pw K x a = K.mul (Frobenius.pw K x a) K.one
    rw [K.mul_comm, K.one_mul]
  | b + 1 => by
    show K.mul (Frobenius.pw K x (a + b)) x = K.mul (Frobenius.pw K x a) (K.mul (Frobenius.pw K x b) x)
    rw [pw_add x a b, K.mul_assoc]

/-- The weight c^cr(x,y). -/
def W (x y : Zp m) : R := Frobenius.pw K c (cr m x y)

theorem w_cocycle (x y z : Zp m) :
    K.mul (W m K c x y) (W m K c ((ring m).add x y) z) = K.mul (W m K c y z) (W m K c x ((ring m).add y z)) := by
  unfold W
  rw [← pw_add, ← pw_add, cocycle]

theorem w_comm (x y : Zp m) : W m K c x y = W m K c y x := by
  unfold W
  rw [cr_comm]

theorem w_zero (y : Zp m) : W m K c (ring m).zero y = K.one := by
  unfold W
  rw [cr_zero]
  rfl

def tsb (s a : Zp m) : Zp m := (ring m).add s ((ring m).neg a)

def tmul (u v : V R (m + 1)) : V R (m + 1) :=
  tb m (fun s => sumK K (fun a => K.mul (K.mul (gt K m u a) (gt K m v (tsb m s a))) (W m K c a (tsb m s a))) (GroupRing.L m))

theorem gt_tmul (u v : V R (m + 1)) (s : Zp m) :
    gt K m (tmul m K c u v) s = sumK K (fun a => K.mul (K.mul (gt K m u a) (gt K m v (tsb m s a))) (W m K c a (tsb m s a))) (GroupRing.L m) :=
  gt_tb K m _ s

theorem tm_comm (u v : V R (m + 1)) : tmul m K c u v = tmul m K c v u := GroupRing.ext K m _ _ (fun s => by
  rw [gt_tmul, gt_tmul]
  have e : sumK K (fun a => K.mul (K.mul (gt K m u a) (gt K m v (tsb m s a))) (W m K c a (tsb m s a))) (GroupRing.L m)
      = sumK K (fun a => (fun b => K.mul (K.mul (gt K m v b) (gt K m u (tsb m s b))) (W m K c b (tsb m s b))) (tsb m s a)) (GroupRing.L m) :=
    sumK_ext K _ _ (fun a => by
      show _ = K.mul (K.mul (gt K m v (tsb m s a)) (gt K m u (tsb m s (tsb m s a)))) (W m K c (tsb m s a) (tsb m s (tsb m s a)))
      rw [show tsb m s (tsb m s a) = a by unfold tsb; lib_ring, K.mul_comm (gt K m v (tsb m s a)), w_comm]) _
  rw [e]
  exact GroupRing.flip K m (fun b => K.mul (K.mul (gt K m v b) (gt K m u (tsb m s b))) (W m K c b (tsb m s b))) s)

theorem tm_one (v : V R (m + 1)) : tmul m K c (gone K m) v = v := GroupRing.ext K m _ _ (fun s => by
  rw [gt_tmul]
  have e : sumK K (fun a => K.mul (K.mul (gt K m (gone K m) a) (gt K m v (tsb m s a))) (W m K c a (tsb m s a))) (GroupRing.L m)
      = sumK K (fun a => K.mul (delta K a (ring m).zero) (K.mul (gt K m v (tsb m s a)) (W m K c a (tsb m s a)))) (GroupRing.L m) :=
    sumK_ext K _ _ (fun a => by unfold gone; rw [gt_tb, K.mul_assoc]) _
  rw [e]
  refine (pick K _ (CMInert.complete_allZ m K) (fun a => K.mul (gt K m v (tsb m s a)) (W m K c a (tsb m s a))) (ring m).zero).trans ?_
  show K.mul (gt K m v (tsb m s (ring m).zero)) (W m K c (ring m).zero (tsb m s (ring m).zero)) = _
  rw [w_zero, show tsb m s (ring m).zero = s by unfold tsb; lib_ring, K.mul_comm, K.one_mul])

theorem tm_dist (u v w : V R (m + 1)) :
    tmul m K c u (gadd K m v w) = gadd K m (tmul m K c u v) (tmul m K c u w) := GroupRing.ext K m _ _ (fun s => by
  unfold gadd
  rw [gt_tmul, gt_tb, gt_tmul, gt_tmul]
  rw [← sumK_add]
  exact sumK_ext K _ _ (fun a => by
    rw [gt_tb, K.distrib, K.mul_comm (K.add _ _), K.distrib, K.mul_comm _ (K.mul (gt K m u a) (gt K m v _)),
      K.mul_comm _ (K.mul (gt K m u a) (gt K m w _))]) _)

theorem trearr (A B C W1 W2 W3 W4 : R) (h : K.mul W1 W2 = K.mul W3 W4) :
    K.mul (K.mul (K.mul (K.mul A B) W1) C) W2 = K.mul (K.mul A (K.mul (K.mul B C) W3)) W4 := by
  calc K.mul (K.mul (K.mul (K.mul A B) W1) C) W2 = K.mul (K.mul (K.mul A B) C) (K.mul W1 W2) := by lib_ring
    _ = K.mul (K.mul (K.mul A B) C) (K.mul W3 W4) := by rw [h]
    _ = K.mul (K.mul A (K.mul (K.mul B C) W3)) W4 := by lib_ring

theorem tm_assoc (u v w : V R (m + 1)) :
    tmul m K c (tmul m K c u v) w = tmul m K c u (tmul m K c v w) := GroupRing.ext K m _ _ (fun s => by
  rw [gt_tmul, gt_tmul]
  have e1 : sumK K (fun b => K.mul (K.mul (gt K m (tmul m K c u v) b) (gt K m w (tsb m s b))) (W m K c b (tsb m s b))) (GroupRing.L m)
      = sumK K (fun b => sumK K (fun a => K.mul (K.mul (K.mul (K.mul (gt K m u a) (gt K m v (tsb m b a))) (W m K c a (tsb m b a)))
          (gt K m w (tsb m s b))) (W m K c b (tsb m s b))) (GroupRing.L m)) (GroupRing.L m) :=
    sumK_ext K _ _ (fun b => by rw [gt_tmul, sumK_mul, sumK_mul]) _
  have e2 : sumK K (fun a => K.mul (K.mul (gt K m u a) (gt K m (tmul m K c v w) (tsb m s a))) (W m K c a (tsb m s a))) (GroupRing.L m)
      = sumK K (fun a => sumK K (fun b => K.mul (K.mul (gt K m u a) (K.mul (K.mul (gt K m v (tsb m b a)) (gt K m w (tsb m s b)))
          (W m K c (tsb m b a) (tsb m s b)))) (W m K c a (tsb m s a))) (GroupRing.L m)) (GroupRing.L m) :=
    sumK_ext K _ _ (fun a => by
      rw [gt_tmul, mul_sumK, sumK_mul]
      have e3 := GroupRing.shift K m (fun b => K.mul (K.mul (gt K m u a) (K.mul (K.mul (gt K m v b) (gt K m w (tsb m (tsb m s a) b)))
          (W m K c b (tsb m (tsb m s a) b)))) (W m K c a (tsb m s a))) ((ring m).neg a)
      rw [← e3]
      exact sumK_ext K _ _ (fun b => by
        show K.mul (K.mul (gt K m u a) (K.mul (K.mul (gt K m v (tsb m b a)) (gt K m w (tsb m (tsb m s a) (tsb m b a))))
          (W m K c (tsb m b a) (tsb m (tsb m s a) (tsb m b a))))) (W m K c a (tsb m s a)) = _
        rw [show tsb m (tsb m s a) (tsb m b a) = tsb m s b by unfold tsb; lib_ring]) _) _
  rw [e1, e2, sumK_swap]
  exact sumK_ext K _ _ (fun a => sumK_ext K _ _ (fun b => by
    have hc := w_cocycle m K c a (tsb m b a) (tsb m s b)
    rw [show (ring m).add a (tsb m b a) = b by unfold tsb; lib_ring,
      show (ring m).add (tsb m b a) (tsb m s b) = tsb m s a by unfold tsb; lib_ring] at hc
    exact trearr K _ _ _ _ _ _ _ hc) _) _)

/-- **K[x]/(x^n − c) as a commutative ring.** -/
def tring : CRing (V R (m + 1)) where
  add := gadd K m
  mul := tmul m K c
  neg := gneg K m
  zero := gzero K m
  one := gone K m
  add_assoc := (gring K m).add_assoc
  add_comm := (gring K m).add_comm
  zero_add := (gring K m).zero_add
  add_neg := (gring K m).add_neg
  mul_assoc := tm_assoc m K c
  mul_comm := tm_comm m K c
  one_mul := tm_one m K c
  distrib := tm_dist m K c

end

end TwistRing

#print axioms TwistRing.cge_le
#print axioms TwistRing.cge_lt
#print axioms TwistRing.cge_zero_of_lt
#print axioms TwistRing.cge_one_of_le
#print axioms TwistRing.add_cancel_right
#print axioms TwistRing.lt_two
#print axioms TwistRing.val_cr
#print axioms TwistRing.mcancel
#print axioms TwistRing.arith
#print axioms TwistRing.cocycle
#print axioms TwistRing.cr_comm
#print axioms TwistRing.cr_zero
#print axioms TwistRing.pw_add
#print axioms TwistRing.w_cocycle
#print axioms TwistRing.w_comm
#print axioms TwistRing.w_zero
#print axioms TwistRing.gt_tmul
#print axioms TwistRing.tm_comm
#print axioms TwistRing.tm_one
#print axioms TwistRing.tm_dist
#print axioms TwistRing.trearr
#print axioms TwistRing.tm_assoc
#print axioms TwistRing.tring
