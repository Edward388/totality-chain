/-
  lib/acc/AccSubsetSum3.lean — T46 shared library (round 1455): the counting step of the F_3 approximation of OR.
  For a 0/1 vector x and a subset R (a 0/1 vector of the same length), dot R x is the number of i in R with x_i = 1,
  mod 3. N r x counts the subsets R with dot R x = r. The three counts add up to 2^n (N_total), and for a nonzero x
  at most half of all subsets give residue 0 (N0_half): 2 * N z0 x <= 2^n. This is the pairing argument (add or
  remove one coordinate of the support), proved by recursion on x.
    dot, eq3, pred3, cntL, N
    N_false, N_true, N_total, N0_half
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccAnfDeg3

namespace LibAccSubsetSum3
open LibAccAnf LibAccAnf3 LibAccAnfIvl LibAccAnfOr LibAccAnfMod3

def dot : List Bool → List Bool → Z3
  | [], _ => .z0
  | _ :: _, [] => .z0
  | false :: R, _ :: x => dot R x
  | true :: R, b :: x => add3 (b3 b) (dot R x)

def eq3 : Z3 → Z3 → Bool
  | .z0, .z0 => true
  | .z1, .z1 => true
  | .z2, .z2 => true
  | .z0, .z1 => false
  | .z0, .z2 => false
  | .z1, .z0 => false
  | .z1, .z2 => false
  | .z2, .z0 => false
  | .z2, .z1 => false

def pred3 : Z3 → Z3
  | .z0 => .z2
  | .z1 => .z0
  | .z2 => .z1

def cntL (f : List Bool → Bool) : List (List Bool) → Nat
  | [] => 0
  | a :: A => (match f a with | true => 1 | false => 0) + cntL f A

theorem cntL_app (f : List Bool → Bool) : ∀ A B : List (List Bool), cntL f (A ++ B) = cntL f A + cntL f B
  | [], B => (Nat.zero_add _).symm
  | a :: A, B => by
    show _ + cntL f (A ++ B) = _ + cntL f A + cntL f B
    rw [cntL_app f A B, Nat.add_assoc]

theorem cntL_map (f : List Bool → Bool) (h : Bool) : ∀ A : List (List Bool),
    cntL f (mapF (List.cons h) A) = cntL (fun R => f (h :: R)) A
  | [] => rfl
  | a :: A => by
    show _ + cntL f (mapF (List.cons h) A) = _ + cntL (fun R => f (h :: R)) A
    rw [cntL_map f h A]

theorem cntL_congr (f g : List Bool → Bool) (e : ∀ R, f R = g R) : ∀ A : List (List Bool), cntL f A = cntL g A
  | [] => rfl
  | a :: A => by
    show _ + cntL f A = _ + cntL g A
    rw [e a, cntL_congr f g e A]

def N (r : Z3) (x : List Bool) : Nat := cntL (fun R => eq3 (dot R x) r) (allV x.length)

theorem N_false (r : Z3) (x : List Bool) : N r (false :: x) = N r x + N r x := by
  show cntL (fun R => eq3 (dot R (false :: x)) r) (mapF (List.cons false) (allV x.length) ++ mapF (List.cons true) (allV x.length)) = _
  rw [cntL_app, cntL_map, cntL_map]
  rw [cntL_congr (fun R => eq3 (dot (false :: R) (false :: x)) r) (fun R => eq3 (dot R x) r) (fun R => rfl) (allV x.length),
    cntL_congr (fun R => eq3 (dot (true :: R) (false :: x)) r) (fun R => eq3 (dot R x) r)
      (fun R => show eq3 (add3 .z0 (dot R x)) r = _ from rfl) (allV x.length)]
  rfl

theorem eq3_shift (d r : Z3) : eq3 (add3 .z1 d) r = eq3 d (pred3 r) := by cases d <;> cases r <;> rfl

theorem N_true (r : Z3) (x : List Bool) : N r (true :: x) = N r x + N (pred3 r) x := by
  show cntL (fun R => eq3 (dot R (true :: x)) r) (mapF (List.cons false) (allV x.length) ++ mapF (List.cons true) (allV x.length)) = _
  rw [cntL_app, cntL_map, cntL_map]
  rw [cntL_congr (fun R => eq3 (dot (false :: R) (true :: x)) r) (fun R => eq3 (dot R x) r) (fun R => rfl) (allV x.length),
    cntL_congr (fun R => eq3 (dot (true :: R) (true :: x)) r) (fun R => eq3 (dot R x) (pred3 r))
      (fun R => eq3_shift (dot R x) r) (allV x.length)]
  rfl

/-- **the three residue counts add up to 2^n.** -/
theorem N_total : ∀ x : List Bool, N .z0 x + N .z1 x + N .z2 x = 2 ^ x.length
  | [] => rfl
  | false :: x => by
    rw [N_false, N_false, N_false]
    show _ = 2 ^ x.length * 2
    rw [← N_total x]
    generalize N .z0 x = a; generalize N .z1 x = b; generalize N .z2 x = c
    lib_nat
  | true :: x => by
    rw [N_true, N_true, N_true]
    show N .z0 x + N .z2 x + (N .z1 x + N .z0 x) + (N .z2 x + N .z1 x) = 2 ^ x.length * 2
    rw [← N_total x]
    generalize N .z0 x = a; generalize N .z1 x = b; generalize N .z2 x = c
    lib_nat

/-- **for a nonzero x at most half of the subsets give residue 0.** -/
theorem N0_half : ∀ x : List Bool, orL x = true → N .z0 x + N .z0 x ≤ 2 ^ x.length
  | [], h => Bool.noConfusion h
  | false :: x, h => by
    rw [N_false]
    show N .z0 x + N .z0 x + (N .z0 x + N .z0 x) ≤ 2 ^ x.length * 2
    have ih := N0_half x h
    generalize N .z0 x + N .z0 x = a at ih ⊢
    generalize 2 ^ x.length = b at ih ⊢
    show a + a ≤ b * 2
    rw [Nat.mul_two]
    exact Nat.add_le_add ih ih
  | true :: x, _ => by
    rw [N_true]
    show N .z0 x + N .z2 x + (N .z0 x + N .z2 x) ≤ 2 ^ x.length * 2
    have t := N_total x
    have h1 : N .z0 x + N .z2 x ≤ 2 ^ x.length := by
      rw [← t]
      generalize N .z0 x = a; generalize N .z1 x = b; generalize N .z2 x = c
      show a + c ≤ a + b + c
      exact Nat.add_le_add_right (Nat.le_add_right a b) c
    rw [Nat.mul_two]
    exact Nat.add_le_add h1 h1

end LibAccSubsetSum3

#print axioms LibAccSubsetSum3.cntL_app
#print axioms LibAccSubsetSum3.cntL_map
#print axioms LibAccSubsetSum3.cntL_congr
#print axioms LibAccSubsetSum3.N_false
#print axioms LibAccSubsetSum3.eq3_shift
#print axioms LibAccSubsetSum3.N_true
#print axioms LibAccSubsetSum3.N_total
#print axioms LibAccSubsetSum3.N0_half
