/-
  lib/acc/AccW5Ip.lean — T46 shared library, P vs NP cell 5' (round 1531, S5-d route P3, step 1).
  Inner product mod 2 is a projection of width-5 layered reachability (LibAccW5Reach.rch). Two layers per pair i:
  layer 2i reads x i (state p stays at p when x i is false, goes to the pending state p + 2 when it is true), layer
  2i + 1 reads y i (p stays; the pending state p + 2 returns to p when y i is false and to the other parity when it is
  true). Every edge bit is a constant or one literal (Ex, Ey). w5_ip: from state 0, after 2 n layers the path ends
  exactly at the parity of the first n products, rch X (2 n) 0 b = (b == pv (ipb x y n)). prX x y is the concrete
  projection (edge bit 25 l + 5 a + b reads x (l / 2) or y (l / 2)); ip_proj: rch (prX x y) (2 n) 0 1 = ipb x y n.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccW5Reach
namespace LibAccW5Ip
set_option autoImplicit false
open LibAccW5Reach (orN ed rch orN_congr lt25)
open LibMod (md dv md_unique)

def bx : Bool → Bool → Bool
  | false, b => b
  | true, b => !b

/-- parity of x 0 y 0 + ... + x (n-1) y (n-1) -/
def ipb (x y : Nat → Bool) : Nat → Bool
  | 0 => false
  | n + 1 => bx (ipb x y n) (x n && y n)

def pv (b : Bool) : Nat := cond b 1 0

/-- layer reading x i: 0 -> 0 and 1 -> 1 when x i is false, 0 -> 2 and 1 -> 3 when it is true -/
def Ex (u : Bool) (a b : Nat) : Bool :=
  (Nat.beq a 0 && Nat.beq b 0 && !u) || (Nat.beq a 0 && Nat.beq b 2 && u) ||
  (Nat.beq a 1 && Nat.beq b 1 && !u) || (Nat.beq a 1 && Nat.beq b 3 && u)

/-- layer reading y i: 0 -> 0, 1 -> 1 always; 2 -> 0 / 3 -> 1 when y i is false, 2 -> 1 / 3 -> 0 when it is true -/
def Ey (v : Bool) (a b : Nat) : Bool :=
  (Nat.beq a 0 && Nat.beq b 0) || (Nat.beq a 1 && Nat.beq b 1) ||
  (Nat.beq a 2 && Nat.beq b 0 && !v) || (Nat.beq a 2 && Nat.beq b 1 && v) ||
  (Nat.beq a 3 && Nat.beq b 1 && !v) || (Nat.beq a 3 && Nat.beq b 0 && v)

theorem ip_step (q u v : Bool) : ∀ b,
    orN (fun c => orN (fun c' => Nat.beq c' (pv q) && Ex u c' c) 5 && Ey v c b) 5 = Nat.beq b (pv (bx q (u && v)))
  | 0 => by cases q <;> cases u <;> cases v <;> rfl
  | 1 => by cases q <;> cases u <;> cases v <;> rfl
  | 2 => by cases q <;> cases u <;> cases v <;> rfl
  | 3 => by cases q <;> cases u <;> cases v <;> rfl
  | 4 => by cases q <;> cases u <;> cases v <;> rfl
  | _ + 5 => by cases q <;> cases u <;> cases v <;> rfl

theorem w5_ip (x y X : Nat → Bool) (h0 : ∀ i a b, a < 5 → b < 5 → ed X (2 * i) a b = Ex (x i) a b)
    (h1 : ∀ i a b, a < 5 → b < 5 → ed X (2 * i + 1) a b = Ey (y i) a b) :
    ∀ n b, b < 5 → rch X (2 * n) 0 b = Nat.beq b (pv (ipb x y n))
  | 0, b, _ => by cases b <;> rfl
  | n + 1, b, hb => by
    have e1 : ∀ c, c < 5 → rch X (2 * n + 1) 0 c = orN (fun c' => Nat.beq c' (pv (ipb x y n)) && Ex (x n) c' c) 5 :=
      fun c hc => by
        show orN (fun c' => rch X (2 * n) 0 c' && ed X (2 * n) c' c) 5 = _
        exact orN_congr _ _ 5 (fun c' hc' => by rw [w5_ip x y X h0 h1 n c' hc', h0 n c' c hc' hc])
    show orN (fun c => rch X (2 * n + 1) 0 c && ed X (2 * n + 1) c b) 5 = _
    rw [orN_congr _ (fun c => orN (fun c' => Nat.beq c' (pv (ipb x y n)) && Ex (x n) c' c) 5 && Ey (y n) c b) 5
      (fun c hc => by rw [e1 c hc, h1 n c b hc hb])]
    exact ip_step _ _ _ b

/-- the projection: edge bit 25 l + 5 a + b reads x (l / 2) on even layers and y (l / 2) on odd layers -/
def prX (x y : Nat → Bool) (j : Nat) : Bool :=
  cond (Nat.beq (md 2 (dv 25 j)) 0) (Ex (x (dv 2 (dv 25 j))) (dv 5 (md 25 j)) (md 5 (md 25 j)))
    (Ey (y (dv 2 (dv 25 j))) (dv 5 (md 25 j)) (md 5 (md 25 j)))

theorem dec25 (l a b : Nat) (ha : a < 5) (hb : b < 5) :
    md 25 (25 * l + 5 * a + b) = 5 * a + b ∧ dv 25 (25 * l + 5 * a + b) = l :=
  md_unique (lt25 a b ha hb) (Nat.add_assoc _ _ _)

theorem dec5 (a b : Nat) (hb : b < 5) : md 5 (5 * a + b) = b ∧ dv 5 (5 * a + b) = a := md_unique hb rfl

theorem pr_even (x y : Nat → Bool) (i a b : Nat) (ha : a < 5) (hb : b < 5) :
    ed (prX x y) (2 * i) a b = Ex (x i) a b := by
  have h2 : md 2 (2 * i) = 0 ∧ dv 2 (2 * i) = i := md_unique (Nat.zero_lt_succ 1) rfl
  show prX x y (25 * (2 * i) + 5 * a + b) = _
  unfold prX
  rw [(dec25 (2 * i) a b ha hb).2, (dec25 (2 * i) a b ha hb).1, h2.1, h2.2, (dec5 a b hb).1, (dec5 a b hb).2]
  rfl

theorem pr_odd (x y : Nat → Bool) (i a b : Nat) (ha : a < 5) (hb : b < 5) :
    ed (prX x y) (2 * i + 1) a b = Ey (y i) a b := by
  have h2 : md 2 (2 * i + 1) = 1 ∧ dv 2 (2 * i + 1) = i := md_unique (Nat.lt_succ_self 1) rfl
  show prX x y (25 * (2 * i + 1) + 5 * a + b) = _
  unfold prX
  rw [(dec25 (2 * i + 1) a b ha hb).2, (dec25 (2 * i + 1) a b ha hb).1, h2.1, h2.2, (dec5 a b hb).1, (dec5 a b hb).2]
  rfl

/-- inner product mod 2 is width-5 reachability of the projection prX x y from 0 to 1 over 2 n layers -/
theorem ip_proj (x y : Nat → Bool) (n : Nat) : rch (prX x y) (2 * n) 0 1 = ipb x y n := by
  rw [w5_ip x y (prX x y) (pr_even x y) (pr_odd x y) n 1 (by decide)]
  cases ipb x y n <;> rfl

end LibAccW5Ip

#print axioms LibAccW5Ip.ip_step
#print axioms LibAccW5Ip.w5_ip
#print axioms LibAccW5Ip.dec25
#print axioms LibAccW5Ip.dec5
#print axioms LibAccW5Ip.pr_even
#print axioms LibAccW5Ip.pr_odd
#print axioms LibAccW5Ip.ip_proj
