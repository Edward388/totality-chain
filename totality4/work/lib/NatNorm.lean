/-
  lib/NatNorm.lean — T41 cycle 268: a reflective normaliser for commutative-semiring identities over Nat
  (the Nat version of tools/RingNorm, with numerals), in Lean 4 core, no axioms.

  An expression `NE` (variables, numerals, +, ·) evaluates in Nat under an assignment given as a list. Its normal form
  is a sorted list of sorted monomials; a numeral n is n copies of the empty monomial. Equal normal forms (checked by
  `rfl`) give equal values:   sound : nf a = nf b → eval l a = eval l b.
-/
namespace NatNorm

inductive NE where
  | var : Nat → NE
  | lit : Nat → NE
  | add : NE → NE → NE
  | mul : NE → NE → NE

def get : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: l, i + 1 => get l i

theorem mul_assoc' (a b : Nat) : ∀ c, a * b * c = a * (b * c)
  | 0 => rfl
  | c + 1 => by
    show a * b * c + a * b = a * (b * c + b)
    rw [Nat.left_distrib, mul_assoc' a b c]

theorem right_distrib' (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.left_distrib, Nat.mul_comm c a, Nat.mul_comm c b]

def eval (l : List Nat) : NE → Nat
  | .var i => get l i
  | .lit n => n
  | .add a b => eval l a + eval l b
  | .mul a b => eval l a * eval l b

def evalM (l : List Nat) : List Nat → Nat
  | [] => 1
  | i :: m => get l i * evalM l m

def evalP (l : List Nat) : List (List Nat) → Nat
  | [] => 0
  | m :: p => evalM l m + evalP l p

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

def mulMono (m : List Nat) (q : List (List Nat)) : List (List Nat) := q.map (fun n => sortN (m ++ n))

def mulP : List (List Nat) → List (List Nat) → List (List Nat)
  | [], _ => []
  | m :: p, q => mulMono m q ++ mulP p q

def rep : Nat → List (List Nat)
  | 0 => []
  | n + 1 => [] :: rep n

def nf0 : NE → List (List Nat)
  | .var i => [[i]]
  | .lit n => rep n
  | .add a b => nf0 a ++ nf0 b
  | .mul a b => mulP (nf0 a) (nf0 b)

def nf (e : NE) : List (List Nat) := sortP (nf0 e)

theorem add_left_comm' (a b c : Nat) : a + (b + c) = b + (a + c) := by
  rw [← Nat.add_assoc, Nat.add_comm a b, Nat.add_assoc]

theorem mul_left_comm' (a b c : Nat) : a * (b * c) = b * (a * c) := by
  rw [← mul_assoc', Nat.mul_comm a b, mul_assoc']

theorem evalM_insN (l : List Nat) (x : Nat) : ∀ m, evalM l (insN x m) = get l x * evalM l m
  | [] => rfl
  | y :: m => by
    unfold insN
    cases Nat.ble x y with
    | true => rfl
    | false =>
      show get l y * evalM l (insN x m) = get l x * (get l y * evalM l m)
      rw [evalM_insN l x m, mul_left_comm']

theorem evalM_sortN (l : List Nat) : ∀ m, evalM l (sortN m) = evalM l m
  | [] => rfl
  | x :: m => by
    show evalM l (insN x (sortN m)) = get l x * evalM l m
    rw [evalM_insN, evalM_sortN l m]

theorem evalM_append (l : List Nat) : ∀ m n, evalM l (m ++ n) = evalM l m * evalM l n
  | [], n => (Nat.one_mul _).symm
  | x :: m, n => by
    show get l x * evalM l (m ++ n) = get l x * evalM l m * evalM l n
    rw [evalM_append l m n, mul_assoc']

theorem evalP_append (l : List Nat) : ∀ p q, evalP l (p ++ q) = evalP l p + evalP l q
  | [], q => (Nat.zero_add _).symm
  | m :: p, q => by
    show evalM l m + evalP l (p ++ q) = evalM l m + evalP l p + evalP l q
    rw [evalP_append l p q, Nat.add_assoc]

theorem evalP_insM (l : List Nat) (x : List Nat) : ∀ p, evalP l (insM x p) = evalM l x + evalP l p
  | [] => rfl
  | y :: p => by
    unfold insM
    cases leL x y with
    | true => rfl
    | false =>
      show evalM l y + evalP l (insM x p) = evalM l x + (evalM l y + evalP l p)
      rw [evalP_insM l x p, add_left_comm']

theorem evalP_sortP (l : List Nat) : ∀ p, evalP l (sortP p) = evalP l p
  | [] => rfl
  | x :: p => by
    show evalP l (insM x (sortP p)) = evalM l x + evalP l p
    rw [evalP_insM, evalP_sortP l p]

theorem evalP_mulMono (l : List Nat) (m : List Nat) : ∀ q, evalP l (mulMono m q) = evalM l m * evalP l q
  | [] => (Nat.mul_zero _).symm
  | n :: q => by
    show evalM l (sortN (m ++ n)) + evalP l (mulMono m q) = evalM l m * (evalM l n + evalP l q)
    rw [evalM_sortN, evalM_append, evalP_mulMono l m q, Nat.left_distrib]

theorem evalP_mulP (l : List Nat) : ∀ p q, evalP l (mulP p q) = evalP l p * evalP l q
  | [], q => (Nat.zero_mul _).symm
  | m :: p, q => by
    show evalP l (mulMono m q ++ mulP p q) = (evalM l m + evalP l p) * evalP l q
    rw [evalP_append, evalP_mulMono, evalP_mulP l p q, right_distrib']

theorem evalP_rep (l : List Nat) : ∀ n, evalP l (rep n) = n
  | 0 => rfl
  | n + 1 => by
    show 1 + evalP l (rep n) = n + 1
    rw [evalP_rep l n, Nat.add_comm]

theorem eval_nf0 (l : List Nat) : ∀ e, eval l e = evalP l (nf0 e)
  | .var i => by show get l i = get l i * 1 + 0; rw [Nat.add_zero, Nat.mul_one]
  | .lit n => (evalP_rep l n).symm
  | .add a b => by
    show eval l a + eval l b = evalP l (nf0 a ++ nf0 b)
    rw [evalP_append, eval_nf0 l a, eval_nf0 l b]
  | .mul a b => by
    show eval l a * eval l b = evalP l (mulP (nf0 a) (nf0 b))
    rw [evalP_mulP, eval_nf0 l a, eval_nf0 l b]

/-- **Soundness.** Equal normal forms ⇒ equal values in Nat. -/
theorem sound (l : List Nat) (a b : NE) (h : nf a = nf b) : eval l a = eval l b := by
  rw [eval_nf0, eval_nf0, ← evalP_sortP l (nf0 a), ← evalP_sortP l (nf0 b)]
  show evalP l (nf a) = evalP l (nf b)
  rw [h]

/-- Test: (x + 2)(y + q) = x y + x q + 2 y + q + q. -/
example (x y q : Nat) : (x + 2) * (y + q) = x * y + x * q + 2 * y + q + q :=
  sound [x, y, q] (.mul (.add (.var 0) (.lit 2)) (.add (.var 1) (.var 2)))
    (.add (.add (.add (.add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2))) (.mul (.lit 2) (.var 1))) (.var 2)) (.var 2))
    rfl

end NatNorm

#print axioms NatNorm.mul_assoc'
#print axioms NatNorm.right_distrib'
#print axioms NatNorm.sound
