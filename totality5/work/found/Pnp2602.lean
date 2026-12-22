/-
  T330 piece 2602. found/Pnp2602 -- W53 correction, piece R3a: the MOD_{3^mu} test as an F_3 sum of monomials.
  IKK eq. (1) (arXiv:2106.02947; original checked) also uses, over F_3, a polynomial of degree < 3^mu in y_i that is
  nonzero exactly when 3^mu divides the number z of true y_i. Derived here (Lucas for p = 3): with c3 z s = (z choose s)
  mod 3, the alternating prefix sum telescopes, sum_{s < m+1} (-1)^s c3 (w+1) s = (-1)^m c3 w m (alt_succ), and
  c3 w (3^mu - 1) = [3^mu divides w + 1] (c3_mm, from the Lucas case c3 (3a+b) (3c+2) = c3 a c * c3 b 2). Summing over
  index sets: sum over size-s subsets of [n] of AND_S y is c3 z s (sum_sub), so
  sum_{s <= 3^mu - 1} (-1)^s sum_{|S| = s} AND_S y = [3^mu divides z] (f3_test).
    * c3, c3_zero, c3_three, c3_r1, c3_r2, c3_gt, luc3_0, luc3_1, luc3_2, r3, q3, r3_1, r3_2, r3_0, q3_0, dz3, dz3_zero,
      tri, mm3, c3_mm, ev_succ, ev_three, ev_mm3, sg, sg_succ, sg_add, As, alt_succ, alt_zero, alt_dz, sumF, sumF_app,
      sumF_cons, sum_sub, sumR, sumR_eq, f3_test.
  CIC dependence: none.
-/
import found.Pnp2599
namespace Found.Pnp2602
set_option autoImplicit false
open Found.Pnp2587 (F3 add mul neg bit add_comm add_assoc distR mul_one mul_zero neg_add)
open Found.Pnp2595 (ev andL sub cntY)

/-- (n choose k) mod 3. -/
def c3 : Nat -> Nat -> F3
  | 0, 0 => F3.o
  | 0, _ + 1 => F3.z
  | _ + 1, 0 => F3.o
  | n + 1, k + 1 => add (c3 n k) (c3 n (k + 1))

theorem c3_zero : forall n, c3 n 0 = F3.o
  | 0 => rfl
  | _ + 1 => rfl

theorem c3_three (n k : Nat) : c3 (n + 3) (k + 3) = add (c3 n k) (c3 n (k + 3)) := by
  show add (add (add (c3 n k) (c3 n (k + 1))) (add (c3 n (k + 1)) (c3 n (k + 2))))
    (add (add (c3 n (k + 1)) (c3 n (k + 2))) (add (c3 n (k + 2)) (c3 n (k + 3)))) = _
  generalize c3 n k = A
  generalize c3 n (k + 1) = B
  generalize c3 n (k + 2) = C
  generalize c3 n (k + 3) = D
  cases A <;> cases B <;> cases C <;> cases D <;> rfl

theorem c3_r1 (n : Nat) : c3 (n + 3) 1 = c3 n 1 := by
  show add (c3 (n + 2) 0) (add (c3 (n + 1) 0) (add (c3 n 0) (c3 n 1))) = _
  rw [c3_zero, c3_zero, c3_zero]; cases c3 n 1 <;> rfl

theorem c3_r2 (n : Nat) : c3 (n + 3) 2 = c3 n 2 := by
  show add (add (c3 (n + 1) 0) (add (c3 n 0) (c3 n 1))) (add (add (c3 n 0) (c3 n 1)) (add (c3 n 1) (c3 n 2))) = _
  rw [c3_zero, c3_zero]
  generalize c3 n 1 = B
  generalize c3 n 2 = C
  cases B <;> cases C <;> rfl

theorem c3_gt : forall (b k : Nat), b < k -> c3 b k = F3.z
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | b + 1, k + 1, h => by
    show add (c3 b k) (c3 b (k + 1)) = F3.z
    rw [c3_gt b k (Nat.lt_of_succ_lt_succ h), c3_gt b (k + 1) (Nat.lt_trans (Nat.lt_of_succ_lt_succ h) (Nat.lt_succ_self k))]; rfl

theorem luc3_0 : forall (a c : Nat), c3 (3 * a) (3 * c + 2) = F3.z
  | 0, c => c3_gt 0 _ (Nat.succ_pos _)
  | a + 1, 0 => by show c3 (3 * a + 3) 2 = F3.z; rw [c3_r2]; exact luc3_0 a 0
  | a + 1, c + 1 => by
    show c3 (3 * a + 3) (3 * c + 2 + 3) = F3.z
    rw [c3_three, luc3_0 a c]; show add F3.z (c3 (3 * a) (3 * (c + 1) + 2)) = F3.z; rw [luc3_0 a (c + 1)]; rfl

theorem luc3_1 : forall (a c : Nat), c3 (3 * a + 1) (3 * c + 2) = F3.z
  | 0, c => c3_gt 1 _ (Nat.succ_lt_succ (Nat.succ_pos _))
  | a + 1, 0 => by show c3 (3 * a + 1 + 3) 2 = F3.z; rw [c3_r2]; exact luc3_1 a 0
  | a + 1, c + 1 => by
    show c3 (3 * a + 1 + 3) (3 * c + 2 + 3) = F3.z
    rw [c3_three, luc3_1 a c]; show add F3.z (c3 (3 * a + 1) (3 * (c + 1) + 2)) = F3.z; rw [luc3_1 a (c + 1)]; rfl

/-- **Lucas case: c3 (3a + 2) (3c + 2) = c3 a c.** -/
theorem luc3_2 : forall (a c : Nat), c3 (3 * a + 2) (3 * c + 2) = c3 a c
  | 0, 0 => rfl
  | 0, c + 1 => c3_gt 2 _ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_pos _)))
  | a + 1, 0 => by show c3 (3 * a + 2 + 3) 2 = c3 (a + 1) 0; rw [c3_r2, luc3_2 a 0, c3_zero, c3_zero]
  | a + 1, c + 1 => by
    show c3 (3 * a + 2 + 3) (3 * c + 2 + 3) = add (c3 a c) (c3 a (c + 1))
    rw [c3_three, luc3_2 a c]; show add (c3 a c) (c3 (3 * a + 2) (3 * (c + 1) + 2)) = _; rw [luc3_2 a (c + 1)]

/-- Remainder and quotient by 3. -/
def r3 : Nat -> Nat
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | n + 3 => r3 n

def q3 : Nat -> Nat
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | n + 3 => q3 n + 1

theorem r3_1 : forall a, r3 (3 * a + 1) = 1
  | 0 => rfl
  | a + 1 => by show r3 (3 * a + 1 + 3) = 1; exact r3_1 a
theorem r3_2 : forall a, r3 (3 * a + 2) = 2
  | 0 => rfl
  | a + 1 => by show r3 (3 * a + 2 + 3) = 2; exact r3_2 a
theorem r3_0 : forall a, r3 (3 * a + 3) = 0
  | 0 => rfl
  | a + 1 => by show r3 (3 * a + 3 + 3) = 0; exact r3_0 a
theorem q3_0 : forall a, q3 (3 * a + 3) = a + 1
  | 0 => rfl
  | a + 1 => by show q3 (3 * a + 3) + 1 = a + 1 + 1; rw [q3_0 a]

/-- dz3 mu z = 1 if 3^mu divides z, else 0. -/
def dz3 : Nat -> Nat -> F3
  | 0, _ => F3.o
  | mu + 1, w => cond (Nat.beq (r3 w) 0) (dz3 mu (q3 w)) F3.z

theorem dz3_zero : forall mu, dz3 mu 0 = F3.o
  | 0 => rfl
  | mu + 1 => by show cond (Nat.beq 0 0) (dz3 mu 0) F3.z = F3.o; rw [dz3_zero mu]; rfl

theorem tri : forall w, (exists a, w = 3 * a) \/ (exists a, w = 3 * a + 1) \/ (exists a, w = 3 * a + 2)
  | 0 => Or.inl ⟨0, rfl⟩
  | w + 1 => by
    cases tri w with
    | inl h => obtain ⟨a, e⟩ := h; exact Or.inr (Or.inl ⟨a, by rw [e]⟩)
    | inr h => cases h with
      | inl h => obtain ⟨a, e⟩ := h; exact Or.inr (Or.inr ⟨a, by rw [e]⟩)
      | inr h => obtain ⟨a, e⟩ := h; exact Or.inl ⟨a + 1, by rw [e]; rfl⟩

def mm3 : Nat -> Nat
  | 0 => 0
  | mu + 1 => 3 * mm3 mu + 2

/-- **c3 w (3^mu - 1) is the test [3^mu divides w + 1].** -/
theorem c3_mm : forall (mu w : Nat), c3 w (mm3 mu) = dz3 mu (w + 1)
  | 0, w => c3_zero w
  | mu + 1, w => by
    show c3 w (3 * mm3 mu + 2) = cond (Nat.beq (r3 (w + 1)) 0) (dz3 mu (q3 (w + 1))) F3.z
    cases tri w with
    | inl h => obtain ⟨a, e⟩ := h; rw [e, luc3_0, r3_1]; rfl
    | inr h => cases h with
      | inl h => obtain ⟨a, e⟩ := h; rw [e, luc3_1]; show F3.z = cond (Nat.beq (r3 (3 * a + 2)) 0) _ _; rw [r3_2]; rfl
      | inr h =>
        obtain ⟨a, e⟩ := h
        rw [e, luc3_2, c3_mm mu a]
        show dz3 mu (a + 1) = cond (Nat.beq (r3 (3 * a + 3)) 0) (dz3 mu (q3 (3 * a + 3))) F3.z
        rw [r3_0, q3_0]; rfl

theorem ev_succ : forall m, ev (m + 1) = !(ev m)
  | 0 => rfl
  | 1 => rfl
  | m + 2 => by show ev (m + 1) = !(ev m); exact ev_succ m

theorem ev_three : forall x, ev (3 * x) = ev x
  | 0 => rfl
  | x + 1 => by
    show ev (3 * x + 2 + 1) = ev (x + 1)
    rw [ev_succ, ev_succ x]; show (!(ev (3 * x))) = _; rw [ev_three x]

theorem ev_mm3 : forall mu, ev (mm3 mu) = true
  | 0 => rfl
  | mu + 1 => by show ev (3 * mm3 mu + 2) = true; show ev (3 * mm3 mu) = true; rw [ev_three]; exact ev_mm3 mu

/-- Sign (-1)^s. -/
def sg (s : Nat) (v : F3) : F3 := cond (ev s) v (neg v)

theorem sg_succ (m : Nat) (v : F3) : sg (m + 1) v = neg (sg m v) := by
  show cond (ev (m + 1)) v (neg v) = neg (cond (ev m) v (neg v))
  rw [ev_succ]; cases ev m <;> cases v <;> rfl

theorem sg_add (m : Nat) (a b : F3) : sg m (add a b) = add (sg m a) (sg m b) := by
  show cond (ev m) _ _ = add (cond (ev m) a (neg a)) (cond (ev m) b (neg b))
  cases ev m with
  | true => rfl
  | false => exact neg_add a b

def As (w : Nat) : Nat -> F3
  | 0 => F3.z
  | m + 1 => add (As w m) (sg m (c3 w m))

/-- **The alternating prefix sum telescopes.** -/
theorem alt_succ (w : Nat) : forall m, As (w + 1) (m + 1) = sg m (c3 w m)
  | 0 => by show add F3.z (sg 0 (c3 (w + 1) 0)) = sg 0 (c3 w 0); rw [c3_zero, c3_zero]; rfl
  | m + 1 => by
    show add (As (w + 1) (m + 1)) (sg (m + 1) (add (c3 w m) (c3 w (m + 1)))) = sg (m + 1) (c3 w (m + 1))
    rw [alt_succ w m, sg_add, sg_succ m (c3 w m)]
    generalize sg m (c3 w m) = P
    generalize sg (m + 1) (c3 w (m + 1)) = Q
    cases P <;> cases Q <;> rfl

theorem alt_zero : forall m, As 0 (m + 1) = F3.o
  | 0 => rfl
  | m + 1 => by
    show add (As 0 (m + 1)) (sg (m + 1) (c3 0 (m + 1))) = F3.o
    rw [alt_zero m]; show add F3.o (sg (m + 1) F3.z) = F3.o
    show add F3.o (cond (ev (m + 1)) F3.z (neg F3.z)) = F3.o
    cases ev (m + 1) <;> rfl

/-- **Alternating sum of binomials up to 3^mu - 1 is the test [3^mu divides z].** -/
theorem alt_dz (mu z : Nat) : As z (mm3 mu + 1) = dz3 mu z := by
  cases z with
  | zero => rw [alt_zero, dz3_zero]
  | succ w =>
    rw [alt_succ, c3_mm]
    show cond (ev (mm3 mu)) _ _ = _
    rw [ev_mm3]; rfl

/-- F_3 sum of the AND monomials over a family of index sets. -/
def sumF (y : Nat -> Bool) : List (List Nat) -> F3
  | [] => F3.z
  | S :: l => add (bit (andL y S)) (sumF y l)

theorem sumF_app (y : Nat -> Bool) : forall l1 l2 : List (List Nat), sumF y (l1 ++ l2) = add (sumF y l1) (sumF y l2)
  | [], l2 => rfl
  | S :: l1, l2 => by
    show add _ (sumF y (l1 ++ l2)) = add (add _ (sumF y l1)) (sumF y l2)
    rw [sumF_app y l1 l2, add_assoc]

theorem sumF_cons (y : Nat -> Bool) (n : Nat) : forall l : List (List Nat),
    sumF y (l.map (fun S => n :: S)) = mul (bit (y n)) (sumF y l)
  | [] => by show F3.z = mul (bit (y n)) F3.z; rw [mul_zero]
  | S :: l => by
    show add (bit (y n && andL y S)) (sumF y (l.map _)) = mul (bit (y n)) (add (bit (andL y S)) (sumF y l))
    rw [sumF_cons y n l, Found.Pnp2587.distL]
    cases y n <;> cases andL y S <;> rfl

/-- **Sum over size-s index sets of the AND monomial is (count choose s) mod 3.** -/
theorem sum_sub (y : Nat -> Bool) : forall n s, sumF y (sub n s) = c3 (cntY y n) s
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | n + 1, 0 => by show add F3.o F3.z = c3 _ 0; rw [c3_zero]; rfl
  | n + 1, s + 1 => by
    show sumF y (sub n (s + 1) ++ (sub n s).map (fun S => n :: S)) = c3 (cntY y n + cond (y n) 1 0) (s + 1)
    rw [sumF_app, sumF_cons, sum_sub y n (s + 1), sum_sub y n s]
    cases y n with
    | false => show add (c3 (cntY y n) (s + 1)) (mul F3.z _) = c3 (cntY y n) (s + 1); rw [Found.Pnp2587.zero_mul, Found.Pnp2587.add_zero]
    | true =>
      show add (c3 (cntY y n) (s + 1)) (mul F3.o (c3 (cntY y n) s)) = add (c3 (cntY y n) s) (c3 (cntY y n) (s + 1))
      rw [Found.Pnp2587.one_mul, add_comm]

/-- Signed sum of the subset sums for sizes 0 .. m - 1. -/
def sumR (y : Nat -> Bool) (n : Nat) : Nat -> F3
  | 0 => F3.z
  | m + 1 => add (sumR y n m) (sg m (sumF y (sub n m)))

theorem sumR_eq (y : Nat -> Bool) (n : Nat) : forall m, sumR y n m = As (cntY y n) m
  | 0 => rfl
  | m + 1 => by
    show add (sumR y n m) (sg m (sumF y (sub n m))) = add (As (cntY y n) m) (sg m (c3 (cntY y n) m))
    rw [sumR_eq y n m, sum_sub]

/-- **The MOD_{3^mu} test as a signed F_3 sum of monomials of degree 0 .. 3^mu - 1.** -/
theorem f3_test (y : Nat -> Bool) (n mu : Nat) : sumR y n (mm3 mu + 1) = dz3 mu (cntY y n) := by
  rw [sumR_eq, alt_dz]

end Found.Pnp2602

#print axioms Found.Pnp2602.c3_zero
#print axioms Found.Pnp2602.c3_three
#print axioms Found.Pnp2602.c3_r1
#print axioms Found.Pnp2602.c3_r2
#print axioms Found.Pnp2602.c3_gt
#print axioms Found.Pnp2602.luc3_0
#print axioms Found.Pnp2602.luc3_1
#print axioms Found.Pnp2602.luc3_2
#print axioms Found.Pnp2602.r3_1
#print axioms Found.Pnp2602.r3_2
#print axioms Found.Pnp2602.r3_0
#print axioms Found.Pnp2602.q3_0
#print axioms Found.Pnp2602.dz3_zero
#print axioms Found.Pnp2602.tri
#print axioms Found.Pnp2602.c3_mm
#print axioms Found.Pnp2602.ev_succ
#print axioms Found.Pnp2602.ev_three
#print axioms Found.Pnp2602.ev_mm3
#print axioms Found.Pnp2602.sg_succ
#print axioms Found.Pnp2602.sg_add
#print axioms Found.Pnp2602.alt_succ
#print axioms Found.Pnp2602.alt_zero
#print axioms Found.Pnp2602.alt_dz
#print axioms Found.Pnp2602.sumF_app
#print axioms Found.Pnp2602.sumF_cons
#print axioms Found.Pnp2602.sum_sub
#print axioms Found.Pnp2602.sumR_eq
#print axioms Found.Pnp2602.f3_test
