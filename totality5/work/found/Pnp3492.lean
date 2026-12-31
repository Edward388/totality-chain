/-
  T330 piece 3492. found/Pnp3492 -- S5 link, part (3b): reachability from c to d as reachability from 0 to 0.
  orN, ed and rch are the definitions of window 4 (lib/acc/AccW5Reach: a width-5 layered graph read from x : Nat -> Bool,
  edge c -> d of layer l is bit 25 l + 5 c + d; rch x n a b: b is reachable from a in n layers), written with the same
  equations. pre x n c d puts one layer in front (the single edge 0 -> c), the n layers of x, and one layer behind (the
  single edge d -> 0). Then reachability from c to d in x over n layers is reachability from 0 to 0 in pre x n c d over
  n + 2 layers (rch_pre), and rch reads only the bits below 25 n (rch_loc).
    * orN, ed, rch, beq_lt, beq_gt, beq_add, beq_5, orN_congr, orN_false, pick_l, pick_r, lt25,
      rch_loc, pre, pre_lo, pre_mid, pre_hi, rch_preA, rch_pre.
  CIC dependence: none.
-/
import found.Pnp3490
import found.Pnp2916
import found.Pnp2484
import found.Pnp2386
namespace Found.Pnp3492
set_option autoImplicit false

def orN (f : Nat -> Bool) : Nat -> Bool
  | 0 => false
  | n + 1 => orN f n || f n

def ed (x : Nat -> Bool) (l a b : Nat) : Bool := x (25 * l + 5 * a + b)

def rch (x : Nat -> Bool) : Nat -> Nat -> Nat -> Bool
  | 0, a, b => Nat.beq a b
  | n + 1, a, b => orN (fun c => rch x n a c && ed x n c b) 5

theorem beq_lt : forall a c : Nat, c < a -> Nat.beq a c = false
  | 0, c, h => absurd h (Nat.not_lt_zero c)
  | _ + 1, 0, _ => rfl
  | a + 1, c + 1, h => beq_lt a c (Nat.lt_of_succ_lt_succ h)

theorem beq_gt : forall a c : Nat, a < c -> Nat.beq a c = false
  | a, 0, h => absurd h (Nat.not_lt_zero a)
  | 0, _ + 1, _ => rfl
  | a + 1, c + 1, h => beq_gt a c (Nat.lt_of_succ_lt_succ h)

theorem beq_add (a b : Nat) : forall k : Nat, Nat.beq (a + k) (b + k) = Nat.beq a b
  | 0 => rfl
  | k + 1 => beq_add a b k

theorem beq_5 : forall a b : Nat, Nat.beq (5 * a) (5 * b) = Nat.beq a b
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | _ + 1, 0 => rfl
  | a + 1, b + 1 => beq_5 a b

theorem orN_congr (f g : Nat -> Bool) : forall n, (forall i, i < n -> f i = g i) -> orN f n = orN g n
  | 0, _ => rfl
  | n + 1, h => by
    show (orN f n || f n) = (orN g n || g n)
    rw [orN_congr f g n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem orN_false (f : Nat -> Bool) : forall n, (forall i, i < n -> f i = false) -> orN f n = false
  | 0, _ => rfl
  | n + 1, h => by
    show (orN f n || f n) = false
    rw [orN_false f n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]; rfl

theorem pick_l (g : Nat -> Bool) (a : Nat) : forall n, a < n -> orN (fun c => Nat.beq a c && g c) n = g a
  | 0, h => absurd h (Nat.not_lt_zero a)
  | n + 1, h => by
    show (orN (fun c => Nat.beq a c && g c) n || (Nat.beq a n && g n)) = g a
    cases Nat.lt_or_ge a n with
    | inl hl =>
      rw [pick_l g a n hl, beq_gt a n hl]
      cases g a <;> rfl
    | inr hg =>
      have e : a = n := Nat.le_antisymm (Nat.le_of_lt_succ h) hg
      subst e
      rw [orN_false _ a (fun i hi => by show (Nat.beq a i && g i) = false; rw [beq_lt a i hi]; rfl), Found.Pnp2484.beq_self]
      cases g a <;> rfl

theorem pick_r (g : Nat -> Bool) (d : Nat) (n : Nat) (h : d < n) : orN (fun e => g e && Nat.beq e d) n = g d := by
  rw [orN_congr (fun e => g e && Nat.beq e d) (fun e => Nat.beq d e && g e) n
    (fun i _ => by rw [Found.Pnp2386.beq_comm i d]; cases g i <;> cases Nat.beq d i <;> rfl)]
  exact pick_l g d n h

theorem lt25 (e b : Nat) (he : e < 5) (hb : b < 5) : 5 * e + b < 25 :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_of_lt_succ hb) (5 * e))
    (Nat.lt_succ_of_le (Nat.add_le_add_right (Nat.mul_le_mul_left 5 (Nat.le_of_lt_succ he)) 4))

theorem rch_loc (x y : Nat -> Bool) : forall m, (forall i, i < 25 * m -> x i = y i) -> forall a b, b < 5 ->
    rch x m a b = rch y m a b
  | 0, _, _, _, _ => rfl
  | m + 1, h, a, b, hb => by
    show orN (fun c => rch x m a c && ed x m c b) 5 = orN (fun c => rch y m a c && ed y m c b) 5
    refine orN_congr _ _ 5 (fun c hc => ?_)
    have hi : 25 * m + 5 * c + b < 25 * (m + 1) := by
      rw [Nat.add_assoc]; exact Nat.add_lt_add_left (lt25 c b hc hb) (25 * m)
    rw [rch_loc x y m (fun i hi' => h i (Nat.lt_of_lt_of_le hi' (Nat.mul_le_mul_left 25 (Nat.le_succ m)))) a c hc]
    show (rch y m a c && x (25 * m + 5 * c + b)) = (rch y m a c && y (25 * m + 5 * c + b))
    rw [h _ hi]

/-- one layer in front with the single edge 0 -> c, the n layers of x, one layer behind with the single edge d -> 0. -/
def pre (x : Nat -> Bool) (n c d : Nat) (i : Nat) : Bool :=
  if i < 25 then Nat.beq i c else if i < 25 * (n + 1) then x (i - 25) else Nat.beq i (25 * (n + 1) + 5 * d)

theorem pre_lo (x : Nat -> Bool) (n c d i : Nat) (h : i < 25) : pre x n c d i = Nat.beq i c := ite_eq_left h

theorem pre_mid (x : Nat -> Bool) (n c d j : Nat) (h : j + 25 < 25 * (n + 1)) : pre x n c d (j + 25) = x j := by
  unfold pre
  rw [ite_eq_right (Nat.not_lt_of_ge (Nat.le_add_left 25 j)), ite_eq_left h, Found.Pnp2916.sub_of_add j 25]

theorem pre_hi (x : Nat -> Bool) (n c d i : Nat) (h : 25 * (n + 1) <= i) : pre x n c d i = Nat.beq i (25 * (n + 1) + 5 * d) := by
  unfold pre
  rw [ite_eq_right (Nat.not_lt_of_ge (Nat.le_trans (Nat.le_add_left 25 (25 * n)) h)), ite_eq_right (Nat.not_lt_of_ge h)]

theorem i1 (m e b : Nat) : 25 * (m + 1) + 5 * e + b = (25 * m + 5 * e + b) + 25 := by lib_nat

theorem rch_preA (x : Nat -> Bool) (n c d : Nat) (hc : c < 5) :
    forall m, m <= n -> forall b, b < 5 -> rch (pre x n c d) (m + 1) 0 b = rch x m c b
  | 0, _, b, hb => by
    show orN (fun e => Nat.beq 0 e && ed (pre x n c d) 0 e b) 5 = Nat.beq c b
    rw [pick_l _ 0 5 (Nat.zero_lt_succ 4)]
    show pre x n c d (25 * 0 + 5 * 0 + b) = Nat.beq c b
    rw [show 25 * 0 + 5 * 0 + b = b from Nat.zero_add b, pre_lo x n c d b (Nat.lt_trans hb (Nat.le_of_ble_eq_true rfl)), Found.Pnp2386.beq_comm]
  | m + 1, hm, b, hb => by
    show orN (fun e => rch (pre x n c d) (m + 1) 0 e && ed (pre x n c d) (m + 1) e b) 5 =
      orN (fun e => rch x m c e && ed x m e b) 5
    refine orN_congr _ _ 5 (fun e he => ?_)
    rw [rch_preA x n c d hc m (Nat.le_trans (Nat.le_succ m) hm) e he]
    show (rch x m c e && pre x n c d (25 * (m + 1) + 5 * e + b)) = (rch x m c e && x (25 * m + 5 * e + b))
    rw [i1, pre_mid x n c d _ ?_]
    rw [← i1, Nat.add_assoc]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (lt25 e b he hb) (25 * (m + 1)))
      (Nat.mul_le_mul_left 25 (Nat.succ_le_succ hm))

theorem i2 (n e : Nat) : 25 * (n + 1) + 5 * e + 0 = 5 * e + 25 * (n + 1) := by lib_nat
theorem i3 (n d : Nat) : 25 * (n + 1) + 5 * d = 5 * d + 25 * (n + 1) := by lib_nat

/-- **reachability from c to d over n layers is reachability from 0 to 0 over n + 2 layers of pre x n c d.** -/
theorem rch_pre (x : Nat -> Bool) (n c d : Nat) (hc : c < 5) (hd : d < 5) :
    rch (pre x n c d) (n + 2) 0 0 = rch x n c d := by
  show orN (fun e => rch (pre x n c d) (n + 1) 0 e && ed (pre x n c d) (n + 1) e 0) 5 = rch x n c d
  rw [orN_congr _ (fun e => rch (pre x n c d) (n + 1) 0 e && Nat.beq e d) 5 (fun e _ => by
    show (rch (pre x n c d) (n + 1) 0 e && pre x n c d (25 * (n + 1) + 5 * e + 0)) = _
    rw [pre_hi x n c d _ (Nat.le_trans (Nat.le_add_right _ (5 * e)) (Nat.le_add_right _ 0)), i2, i3, beq_add, beq_5])]
  rw [pick_r _ d 5 hd]
  exact rch_preA x n c d hc n (Nat.le_refl n) d hd

end Found.Pnp3492

#print axioms Found.Pnp3492.beq_lt
#print axioms Found.Pnp3492.beq_gt
#print axioms Found.Pnp3492.beq_add
#print axioms Found.Pnp3492.beq_5
#print axioms Found.Pnp3492.orN_congr
#print axioms Found.Pnp3492.orN_false
#print axioms Found.Pnp3492.pick_l
#print axioms Found.Pnp3492.pick_r
#print axioms Found.Pnp3492.lt25
#print axioms Found.Pnp3492.rch_loc
#print axioms Found.Pnp3492.pre_lo
#print axioms Found.Pnp3492.pre_mid
#print axioms Found.Pnp3492.pre_hi
#print axioms Found.Pnp3492.i1
#print axioms Found.Pnp3492.rch_preA
#print axioms Found.Pnp3492.i2
#print axioms Found.Pnp3492.i3
#print axioms Found.Pnp3492.rch_pre
