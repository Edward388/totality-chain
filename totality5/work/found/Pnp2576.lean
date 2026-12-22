/-
  T330 piece 2576. found/Pnp2576 -- W53 attack (d), step D5a: arithmetic of the field F_4 and finite products.
  F4 = Bool × Bool, the pair (a, b) standing for a + b w with w^2 = w + 1. Addition is componentwise xor.
  The ring identities used later are checked over all cases. Products over j < n (prodF) are congruent and
  can single out one factor (prod_out). wp k = w^k has period 3 (wp_add3).
    * F4, add, mul, one, zero, om, bit, add_comm, add_assoc, add_zero, zero_add, add_self, mul_comm, mul_assoc,
      mul_one, one_mul, mul_zero, zero_mul, distL, distR, mul_rcomm, prodF, prod_congr, prod_out, wp, om3, wp_add3.
  CIC dependence: none.
-/
import found.Pnp2566
namespace Found.Pnp2576
set_option autoImplicit false

abbrev F4 := Bool × Bool

def add (x y : F4) : F4 := (xor x.1 y.1, xor x.2 y.2)
def mul (x y : F4) : F4 :=
  (xor (x.1 && y.1) (x.2 && y.2), xor (xor (x.1 && y.2) (x.2 && y.1)) (x.2 && y.2))
def one : F4 := (true, false)
def zero : F4 := (false, false)
def om : F4 := (false, true)
def bit (b : Bool) : F4 := cond b one zero

theorem add_comm (x y : F4) : add x y = add y x := by
  cases x with | mk a b => cases y with | mk c d => cases a <;> cases b <;> cases c <;> cases d <;> rfl
theorem add_assoc (x y z : F4) : add (add x y) z = add x (add y z) := by
  cases x with | mk a b => cases y with | mk c d => cases z with | mk e f =>
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl
theorem add_zero (x : F4) : add x zero = x := by cases x with | mk a b => cases a <;> cases b <;> rfl
theorem zero_add (x : F4) : add zero x = x := by cases x with | mk a b => cases a <;> cases b <;> rfl
theorem add_self (x : F4) : add x x = zero := by cases x with | mk a b => cases a <;> cases b <;> rfl
theorem mul_comm (x y : F4) : mul x y = mul y x := by
  cases x with | mk a b => cases y with | mk c d => cases a <;> cases b <;> cases c <;> cases d <;> rfl
theorem mul_assoc (x y z : F4) : mul (mul x y) z = mul x (mul y z) := by
  cases x with | mk a b => cases y with | mk c d => cases z with | mk e f =>
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl
theorem mul_one (x : F4) : mul x one = x := by cases x with | mk a b => cases a <;> cases b <;> rfl
theorem one_mul (x : F4) : mul one x = x := by cases x with | mk a b => cases a <;> cases b <;> rfl
theorem mul_zero (x : F4) : mul x zero = zero := by cases x with | mk a b => cases a <;> cases b <;> rfl
theorem zero_mul (x : F4) : mul zero x = zero := by cases x with | mk a b => cases a <;> cases b <;> rfl
theorem distL (x y z : F4) : mul x (add y z) = add (mul x y) (mul x z) := by
  cases x with | mk a b => cases y with | mk c d => cases z with | mk e f =>
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl
theorem distR (x y z : F4) : mul (add x y) z = add (mul x z) (mul y z) := by
  cases x with | mk a b => cases y with | mk c d => cases z with | mk e f =>
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl
theorem mul_rcomm (x y z : F4) : mul (mul x y) z = mul (mul x z) y := by
  cases x with | mk a b => cases y with | mk c d => cases z with | mk e f =>
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl

def prodF (f : Nat -> F4) : Nat -> F4
  | 0 => one
  | n + 1 => mul (prodF f n) (f n)

theorem prod_congr (f g : Nat -> F4) : forall n : Nat, (forall j, j < n -> f j = g j) -> prodF f n = prodF g n
  | 0, _ => rfl
  | n + 1, h => by
    show mul (prodF f n) (f n) = mul (prodF g n) (g n)
    rw [prod_congr f g n (fun j hj => h j (Nat.lt_succ_of_lt hj)), h n (Nat.lt_succ_self n)]

/-- **Single out the factor k.** -/
theorem prod_out (f : Nat -> F4) (k : Nat) : forall n : Nat, k < n ->
    prodF f n = mul (prodF (fun j => cond (Nat.beq j k) one (f j)) n) (f k)
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
    show mul (prodF f n) (f n) = mul (mul (prodF (fun j => cond (Nat.beq j k) one (f j)) n) (cond (Nat.beq n k) one (f n))) (f k)
    cases Found.Pnp2566.le_cases k n (Nat.le_of_lt_succ h) with
    | inl e =>
      rw [e, Found.Pnp2565.beq_self]
      show mul (prodF f n) (f n) = mul (mul (prodF (fun j => cond (Nat.beq j n) one (f j)) n) one) (f n)
      rw [mul_one, prod_congr f (fun j => cond (Nat.beq j n) one (f j)) n (fun j hj => by
        show f j = cond (Nat.beq j n) one (f j)
        rw [Found.Pnp2565.beq_ne' (Nat.ne_of_lt hj)]; rfl)]
    | inr l =>
      rw [Found.Pnp2565.beq_ne' (Nat.ne_of_gt l)]
      show mul (prodF f n) (f n) = mul (mul (prodF (fun j => cond (Nat.beq j k) one (f j)) n) (f n)) (f k)
      rw [prod_out f k n l, mul_rcomm]

def wp : Nat -> F4
  | 0 => one
  | k + 1 => mul om (wp k)

theorem om3 (y : F4) : mul om (mul om (mul om y)) = y := by cases y with | mk a b => cases a <;> cases b <;> rfl

theorem wp_add3 (k : Nat) : wp (k + 3) = wp k := om3 (wp k)

end Found.Pnp2576

#print axioms Found.Pnp2576.add_comm
#print axioms Found.Pnp2576.add_assoc
#print axioms Found.Pnp2576.add_zero
#print axioms Found.Pnp2576.zero_add
#print axioms Found.Pnp2576.add_self
#print axioms Found.Pnp2576.mul_comm
#print axioms Found.Pnp2576.mul_assoc
#print axioms Found.Pnp2576.mul_one
#print axioms Found.Pnp2576.one_mul
#print axioms Found.Pnp2576.mul_zero
#print axioms Found.Pnp2576.zero_mul
#print axioms Found.Pnp2576.distL
#print axioms Found.Pnp2576.distR
#print axioms Found.Pnp2576.mul_rcomm
#print axioms Found.Pnp2576.prod_congr
#print axioms Found.Pnp2576.prod_out
#print axioms Found.Pnp2576.om3
#print axioms Found.Pnp2576.wp_add3
