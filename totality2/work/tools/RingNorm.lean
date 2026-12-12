/-
  tools/RingNorm.lean — a reflective normaliser for commutative-semiring identities over a CRing,
  in Lean 4 core, with its soundness proof (no axioms). Infrastructure for T37/T39/T41 (cycle 36).

  An expression `PE` (variables, 1, +, ·) evaluates in any `CRing` under an assignment ρ. Its normal
  form is a sorted list of sorted monomials (a monomial is a list of variable indices; repetition is
  the coefficient). If two expressions have the same normal form (checked by `rfl`), they evaluate to
  the same element of every commutative ring:
      norm_sound : nf a = nf b → eval ρ a = eval ρ b.
  Identities with subtraction are used in the form A + C = B + D.
-/
import DetChain

namespace RingNorm
open DetChain

inductive PE where
  | var : Nat → PE
  | one : PE
  | add : PE → PE → PE
  | mul : PE → PE → PE

section Ring
variable {R : Type} (K : CRing R)

def eval (ρ : Nat → R) : PE → R
  | .var i => ρ i
  | .one => K.one
  | .add a b => K.add (eval ρ a) (eval ρ b)
  | .mul a b => K.mul (eval ρ a) (eval ρ b)

def evalM (ρ : Nat → R) : List Nat → R
  | [] => K.one
  | i :: m => K.mul (ρ i) (evalM ρ m)

def evalP (ρ : Nat → R) : List (List Nat) → R
  | [] => K.zero
  | m :: p => K.add (evalM K ρ m) (evalP ρ p)

/-! ## Sorting -/

def insN (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: l => cond (Nat.ble x y) (x :: y :: l) (y :: insN x l)

def sortN : List Nat → List Nat
  | [] => []
  | x :: l => insN x (sortN l)

def leL : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: l, y :: m => Nat.blt x y || (Nat.beq x y && leL l m)

def insM (x : List Nat) : List (List Nat) → List (List Nat)
  | [] => [x]
  | y :: l => cond (leL x y) (x :: y :: l) (y :: insM x l)

def sortP : List (List Nat) → List (List Nat)
  | [] => []
  | x :: l => insM x (sortP l)

/-! ## Normal form -/

def mulMono (m : List Nat) (q : List (List Nat)) : List (List Nat) := q.map (fun n => sortN (m ++ n))

def mulP : List (List Nat) → List (List Nat) → List (List Nat)
  | [], _ => []
  | m :: p, q => mulMono m q ++ mulP p q

def nf0 : PE → List (List Nat)
  | .var i => [[i]]
  | .one => [[]]
  | .add a b => nf0 a ++ nf0 b
  | .mul a b => mulP (nf0 a) (nf0 b)

def nf (e : PE) : List (List Nat) := sortP (nf0 e)

/-! ## Soundness -/

theorem add_left_comm' (a b c : R) : K.add a (K.add b c) = K.add b (K.add a c) := by
  rw [← K.add_assoc, K.add_comm a b, K.add_assoc]

theorem mul_left_comm' (a b c : R) : K.mul a (K.mul b c) = K.mul b (K.mul a c) := by
  rw [← K.mul_assoc, K.mul_comm a b, K.mul_assoc]

theorem evalM_insN (ρ : Nat → R) (x : Nat) : ∀ m, evalM K ρ (insN x m) = K.mul (ρ x) (evalM K ρ m)
  | [] => rfl
  | y :: l => by
    unfold insN
    cases Nat.ble x y with
    | true => rfl
    | false =>
      show K.mul (ρ y) (evalM K ρ (insN x l)) = K.mul (ρ x) (K.mul (ρ y) (evalM K ρ l))
      rw [evalM_insN ρ x l, mul_left_comm']

theorem evalM_sortN (ρ : Nat → R) : ∀ m, evalM K ρ (sortN m) = evalM K ρ m
  | [] => rfl
  | x :: l => by
    show evalM K ρ (insN x (sortN l)) = K.mul (ρ x) (evalM K ρ l)
    rw [evalM_insN, evalM_sortN ρ l]

theorem evalM_append (ρ : Nat → R) : ∀ m n, evalM K ρ (m ++ n) = K.mul (evalM K ρ m) (evalM K ρ n)
  | [], n => (K.one_mul _).symm
  | x :: m, n => by
    show K.mul (ρ x) (evalM K ρ (m ++ n)) = K.mul (K.mul (ρ x) (evalM K ρ m)) (evalM K ρ n)
    rw [evalM_append ρ m n, K.mul_assoc]

theorem evalP_append (ρ : Nat → R) : ∀ p q, evalP K ρ (p ++ q) = K.add (evalP K ρ p) (evalP K ρ q)
  | [], q => (K.zero_add _).symm
  | m :: p, q => by
    show K.add (evalM K ρ m) (evalP K ρ (p ++ q)) = K.add (K.add (evalM K ρ m) (evalP K ρ p)) (evalP K ρ q)
    rw [evalP_append ρ p q, K.add_assoc]

theorem evalP_insM (ρ : Nat → R) (x : List Nat) : ∀ p, evalP K ρ (insM x p) = K.add (evalM K ρ x) (evalP K ρ p)
  | [] => rfl
  | y :: l => by
    unfold insM
    cases leL x y with
    | true => rfl
    | false =>
      show K.add (evalM K ρ y) (evalP K ρ (insM x l)) = K.add (evalM K ρ x) (K.add (evalM K ρ y) (evalP K ρ l))
      rw [evalP_insM ρ x l, add_left_comm']

theorem evalP_sortP (ρ : Nat → R) : ∀ p, evalP K ρ (sortP p) = evalP K ρ p
  | [] => rfl
  | x :: l => by
    show evalP K ρ (insM x (sortP l)) = K.add (evalM K ρ x) (evalP K ρ l)
    rw [evalP_insM, evalP_sortP ρ l]

theorem evalP_mulMono (ρ : Nat → R) (m : List Nat) : ∀ q,
    evalP K ρ (mulMono m q) = K.mul (evalM K ρ m) (evalP K ρ q)
  | [] => (mul_zero K _).symm
  | n :: q => by
    show K.add (evalM K ρ (sortN (m ++ n))) (evalP K ρ (mulMono m q))
      = K.mul (evalM K ρ m) (K.add (evalM K ρ n) (evalP K ρ q))
    rw [evalM_sortN, evalM_append, evalP_mulMono ρ m q, K.distrib]

theorem evalP_mulP (ρ : Nat → R) : ∀ p q, evalP K ρ (mulP p q) = K.mul (evalP K ρ p) (evalP K ρ q)
  | [], q => (zero_mul' K _).symm
  | m :: p, q => by
    show evalP K ρ (mulMono m q ++ mulP p q) = K.mul (K.add (evalM K ρ m) (evalP K ρ p)) (evalP K ρ q)
    rw [evalP_append, evalP_mulMono, evalP_mulP ρ p q, right_distrib K]

theorem eval_nf0 (ρ : Nat → R) : ∀ e, eval K ρ e = evalP K ρ (nf0 e)
  | .var i => by show ρ i = K.add (K.mul (ρ i) K.one) K.zero; rw [add_zero', K.mul_comm, K.one_mul]
  | .one => by show K.one = K.add K.one K.zero; rw [add_zero']
  | .add a b => by
    show K.add (eval K ρ a) (eval K ρ b) = evalP K ρ (nf0 a ++ nf0 b)
    rw [evalP_append, eval_nf0 ρ a, eval_nf0 ρ b]
  | .mul a b => by
    show K.mul (eval K ρ a) (eval K ρ b) = evalP K ρ (mulP (nf0 a) (nf0 b))
    rw [evalP_mulP, eval_nf0 ρ a, eval_nf0 ρ b]

/-- **Soundness.** Equal normal forms ⇒ equal values in every commutative ring. -/
theorem norm_sound (ρ : Nat → R) (a b : PE) (h : nf a = nf b) : eval K ρ a = eval K ρ b := by
  rw [eval_nf0, eval_nf0, ← evalP_sortP K ρ (nf0 a), ← evalP_sortP K ρ (nf0 b)]
  show evalP K ρ (nf a) = evalP K ρ (nf b)
  rw [h]

end Ring

/-- Test: (x + y)(x + y) = x x + (x y + x y) + y y. -/
example {R : Type} (K : CRing R) (x y : R) :
    K.mul (K.add x y) (K.add x y) = K.add (K.add (K.mul x x) (K.add (K.mul x y) (K.mul x y))) (K.mul y y) :=
  norm_sound K (fun i => if i = 0 then x else y)
    (.mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1)))
    (.add (.add (.mul (.var 0) (.var 0)) (.add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1)))) (.mul (.var 1) (.var 1)))
    rfl

end RingNorm

#print axioms RingNorm.norm_sound
