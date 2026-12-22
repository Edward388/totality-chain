/-
  T330 piece 2492. found/Pnp2492 -- W37 tool (cc), step 1: AND is not a sparse sum of Z_3 characters over F_4.
  Walls avoided: W48 (the IP target is cheap for MOD_2 o MOD_3; here the target is AND and the measure counts
  Z_3-characters with values in F_4, a field of characteristic 2 that contains the cube roots of unity), W49 (exact
  F_2 measures only see the degree), W46 (exact, no approximation).
  F4 = {0, 1, w, w^2}. A term (c, a) with a a word over Z_3 of length n is the function
  x |-> c * prod_i w^(a_i x_i) on {0,1}^n. For every symbol k the functional (p, q) |-> w^k p + q kills the column of
  symbol k and maps the column (0, 1) of AND to 1, so applying it to the first coordinate (step) turns a sum of r terms
  for AND_(n+1) into a sum for AND_n with the terms of first symbol k removed (sum_step, and_step). Choosing k most
  frequent keeps at most 2r/3 terms (pick, len_step, cnt_sum), so every sum of terms equal to AND_n has
  3^n <= 2^n * (number of terms) (and_sparse).
    * F4, add, mul, S3, pw, eqS, u, prodU, Tm, val, sumT, andF, AllLen, step, cnt;
    * dist5, one_term, sum_step, and_step, all_step, len_step, cnt_sum, pick, three_le, and_sparse.
  CIC dependence: none.
-/
import lib.Semi
import found.Owf117
namespace Found.Pnp2492
set_option autoImplicit false

inductive F4 where
  | z | o | w | v

def add : F4 -> F4 -> F4
  | .z, b => b
  | .o, .z => .o
  | .o, .o => .z
  | .o, .w => .v
  | .o, .v => .w
  | .w, .z => .w
  | .w, .o => .v
  | .w, .w => .z
  | .w, .v => .o
  | .v, .z => .v
  | .v, .o => .w
  | .v, .w => .o
  | .v, .v => .z

def mul : F4 -> F4 -> F4
  | .z, _ => .z
  | .o, b => b
  | .w, .z => .z
  | .w, .o => .w
  | .w, .w => .v
  | .w, .v => .o
  | .v, .z => .z
  | .v, .o => .v
  | .v, .w => .o
  | .v, .v => .w

inductive S3 where
  | s0 | s1 | s2

/-- w^j. -/
def pw : S3 -> F4
  | .s0 => .o
  | .s1 => .w
  | .s2 => .v

def eqS : S3 -> S3 -> Bool
  | .s0, .s0 => true
  | .s0, .s1 => false
  | .s0, .s2 => false
  | .s1, .s0 => false
  | .s1, .s1 => true
  | .s1, .s2 => false
  | .s2, .s0 => false
  | .s2, .s1 => false
  | .s2, .s2 => true

/-- w^(j b) for a bit b. -/
def u (j : S3) (b : Bool) : F4 := cond b (pw j) .o

def prodU : List S3 -> List Bool -> F4
  | [], [] => .o
  | [], _ :: _ => .o
  | _ :: _, [] => .o
  | j :: a, b :: x => mul (u j b) (prodU a x)

abbrev Tm := Prod F4 (List S3)

def val (t : Tm) (x : List Bool) : F4 := mul t.1 (prodU t.2 x)

def sumT : List Tm -> List Bool -> F4
  | [], _ => .z
  | t :: T, x => add (val t x) (sumT T x)

def andF : List Bool -> F4
  | [] => .o
  | b :: x => cond b (andF x) .z

def AllLen (n : Nat) : List Tm -> Prop
  | [] => True
  | t :: T => t.2.length = n /\ AllLen n T

/-- Apply the functional of symbol k to the first coordinate. -/
def step (k : S3) : List Tm -> List Tm
  | [] => []
  | (c, []) :: T => (c, []) :: step k T
  | (c, j :: a) :: T => cond (eqS j k) (step k T) ((mul c (add (pw k) (pw j)), a) :: step k T)

def cnt (k : S3) : List Tm -> Nat
  | [] => 0
  | (_, []) :: T => cnt k T
  | (_, j :: _) :: T => cond (eqS j k) (cnt k T + 1) (cnt k T)

theorem dist5 (L A B C D : F4) :
    add (mul L (add A B)) (add C D) = add (add (mul L A) C) (add (mul L B) D) := by
  cases L <;> cases A <;> cases B <;> cases C <;> cases D <;> rfl

theorem one_term (k j : S3) (c P : F4) :
    add (mul (pw k) (mul c (mul .o P))) (mul c (mul (pw j) P)) =
      cond (eqS j k) .z (mul (mul c (add (pw k) (pw j))) P) := by
  cases k <;> cases j <;> cases c <;> cases P <;> rfl

theorem sum_step (k : S3) (n : Nat) (x : List Bool) : forall T : List Tm, AllLen (n + 1) T ->
    sumT (step k T) x = add (mul (pw k) (sumT T (false :: x))) (sumT T (true :: x))
  | [], _ => by cases k <;> rfl
  | (c, []) :: T, h => Nat.noConfusion h.1
  | (c, j :: a) :: T, h => by
    have ih := sum_step k n x T h.2
    have e1 : sumT ((c, j :: a) :: T) (false :: x) = add (mul c (mul .o (prodU a x))) (sumT T (false :: x)) := rfl
    have e2 : sumT ((c, j :: a) :: T) (true :: x) = add (mul c (mul (pw j) (prodU a x))) (sumT T (true :: x)) := rfl
    rw [e1, e2, dist5, ← ih, one_term]
    show sumT (cond (eqS j k) (step k T) ((mul c (add (pw k) (pw j)), a) :: step k T)) x = _
    cases eqS j k with
    | true => show sumT (step k T) x = add .z (sumT (step k T) x); rfl
    | false => rfl

theorem and_step (k : S3) (x : List Bool) :
    add (mul (pw k) (andF (false :: x))) (andF (true :: x)) = andF x := by
  show add (mul (pw k) .z) (andF x) = andF x
  cases k <;> cases andF x <;> rfl

theorem all_step (k : S3) (n : Nat) : forall T : List Tm, AllLen (n + 1) T -> AllLen n (step k T)
  | [], _ => True.intro
  | (c, []) :: T, h => Nat.noConfusion h.1
  | (c, j :: a) :: T, h => by
    have ih := all_step k n T h.2
    show AllLen n (cond (eqS j k) (step k T) ((mul c (add (pw k) (pw j)), a) :: step k T))
    cases eqS j k with
    | true => exact ih
    | false => exact ⟨Nat.succ.inj h.1, ih⟩

theorem len_step (k : S3) : forall T : List Tm, (step k T).length + cnt k T = T.length
  | [] => rfl
  | (c, []) :: T => by
    show (step k T).length + 1 + cnt k T = T.length + 1
    rw [← len_step k T]; generalize (step k T).length = p; generalize cnt k T = q; lib_nat
  | (c, j :: a) :: T => by
    have ih := len_step k T
    show (cond (eqS j k) (step k T) ((mul c (add (pw k) (pw j)), a) :: step k T)).length +
      cond (eqS j k) (cnt k T + 1) (cnt k T) = T.length + 1
    rw [← ih]
    cases eqS j k with
    | true =>
      show (step k T).length + (cnt k T + 1) = (step k T).length + cnt k T + 1
      rfl
    | false =>
      show (step k T).length + 1 + cnt k T = (step k T).length + cnt k T + 1
      generalize (step k T).length = p; generalize cnt k T = q; lib_nat

theorem cnt_sum (n : Nat) : forall T : List Tm, AllLen (n + 1) T -> cnt .s0 T + cnt .s1 T + cnt .s2 T = T.length
  | [], _ => rfl
  | (c, []) :: T, h => Nat.noConfusion h.1
  | (c, j :: a) :: T, h => by
    have ih := cnt_sum n T h.2
    cases j with
    | s0 =>
      show cnt .s0 T + 1 + cnt .s1 T + cnt .s2 T = T.length + 1
      rw [← ih]; generalize cnt .s0 T = p; generalize cnt .s1 T = q; generalize cnt .s2 T = r; lib_nat
    | s1 =>
      show cnt .s0 T + (cnt .s1 T + 1) + cnt .s2 T = T.length + 1
      rw [← ih]; generalize cnt .s0 T = p; generalize cnt .s1 T = q; generalize cnt .s2 T = r; lib_nat
    | s2 =>
      show cnt .s0 T + cnt .s1 T + (cnt .s2 T + 1) = T.length + 1
      rw [← ih]; generalize cnt .s0 T = p; generalize cnt .s1 T = q; generalize cnt .s2 T = r; lib_nat

theorem three_le (a b c : Nat) : a + b + c <= 3 * a \/ a + b + c <= 3 * b \/ a + b + c <= 3 * c := by
  cases Nat.lt_or_ge (3 * a) (a + b + c) with
  | inr h => exact Or.inl h
  | inl ha =>
    cases Nat.lt_or_ge (3 * b) (a + b + c) with
    | inr h => exact Or.inr (Or.inl h)
    | inl hb =>
      cases Nat.lt_or_ge (3 * c) (a + b + c) with
      | inr h => exact Or.inr (Or.inr h)
      | inl hc =>
        have s := Nat.add_lt_add (Nat.add_lt_add ha hb) hc
        have e : 3 * a + 3 * b + 3 * c = a + b + c + (a + b + c) + (a + b + c) := by lib_nat
        rw [e] at s
        exact absurd s (Nat.lt_irrefl _)

theorem pick (n : Nat) (T : List Tm) (h : AllLen (n + 1) T) : exists k : S3, T.length <= 3 * cnt k T := by
  have e := cnt_sum n T h
  rw [← e]
  cases three_le (cnt .s0 T) (cnt .s1 T) (cnt .s2 T) with
  | inl h0 => exact ⟨.s0, h0⟩
  | inr h12 =>
    cases h12 with
    | inl h1 => exact ⟨.s1, h1⟩
    | inr h2 => exact ⟨.s2, h2⟩

/-- **AND of n bits is not a sum of fewer than (3/2)^n terms.** -/
theorem and_sparse : forall (n : Nat) (T : List Tm), AllLen n T ->
    (forall x : List Bool, x.length = n -> sumT T x = andF x) -> 3 ^ n <= 2 ^ n * T.length
  | 0, [], _, h => F4.noConfusion (h [] rfl)
  | 0, t :: T, _, _ => by
    show 1 <= 1 * (T.length + 1)
    rw [Nat.one_mul]; exact Nat.succ_le_succ (Nat.zero_le _)
  | n + 1, T, hA, h => by
    cases pick n T hA with
    | intro k hk =>
      have ih := and_sparse n (step k T) (all_step k n T hA) (fun x hx => by
        rw [sum_step k n x T hA, h (false :: x) (congrArg Nat.succ hx), h (true :: x) (congrArg Nat.succ hx)]
        exact and_step k x)
      have hl := len_step k T
      have h3 : 3 * (step k T).length <= 2 * T.length := by
        apply Found.Owf117.cancel_r _ _ T.length
        have e1 : 3 * (step k T).length + T.length <= 3 * (step k T).length + 3 * cnt k T :=
          Nat.add_le_add_left hk _
        have e2 : 3 * (step k T).length + 3 * cnt k T = 2 * T.length + T.length := by
          rw [← hl]; generalize (step k T).length = p; generalize cnt k T = q; lib_nat
        rw [e2] at e1; exact e1
      have m1 : 3 ^ n * 3 <= 2 ^ n * (step k T).length * 3 := Nat.mul_le_mul_right 3 ih
      have m2 : 2 ^ n * (step k T).length * 3 = 2 ^ n * (3 * (step k T).length) := by
        generalize 2 ^ n = A; generalize (step k T).length = p; lib_nat
      have m3 : 2 ^ n * (3 * (step k T).length) <= 2 ^ n * (2 * T.length) := Nat.mul_le_mul_left _ h3
      have m4 : 2 ^ n * (2 * T.length) = 2 ^ n * 2 * T.length := by
        generalize 2 ^ n = A; generalize T.length = p; lib_nat
      show 3 ^ n * 3 <= 2 ^ n * 2 * T.length
      rw [m2] at m1; rw [m4] at m3
      exact Nat.le_trans m1 m3

end Found.Pnp2492

#print axioms Found.Pnp2492.dist5
#print axioms Found.Pnp2492.one_term
#print axioms Found.Pnp2492.sum_step
#print axioms Found.Pnp2492.and_step
#print axioms Found.Pnp2492.all_step
#print axioms Found.Pnp2492.len_step
#print axioms Found.Pnp2492.cnt_sum
#print axioms Found.Pnp2492.three_le
#print axioms Found.Pnp2492.pick
#print axioms Found.Pnp2492.and_sparse
