/-
  lib/acc/AccMultilin.lean — T46 shared library, ACC0 groundwork (P vs NP step 3): multilinear polynomials over
  Boolean inputs with monomials as bit masks (x^2 = x is built in).
    b0, hf             lowest bit and the rest (own functions; Nat.testBit is not used)
    bitN x i           bit i of x
    subB n M x         every one of the n low bits of M is set in x (the monomial M is 1 at x)
    orW n M N          bitwise OR of the n low bits (product of two monomials)
    PolM, evalM        integer combinations of monomials and their value at an input mask x
    mulM               product of two polynomials (pairwise OR of masks, product of coefficients)
    subB_orW           the product monomial is 1 exactly when both are 1
    evalM_mulM         eval (P · Q) = eval P · eval Q at every input mask
    lenM_mulM          the product has |P| · |Q| monomials
    subB_bits          subB n M x = true  ⇔  ∀ i < n, bitN M i = true → bitN x i = true
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.IntRing
import lib.ModN

namespace LibAccMultilin
open LibMod LibInt

/-- the lowest bit of x. -/
def b0 (x : Nat) : Bool :=
  match md 2 x with
  | 0 => false
  | _ + 1 => true

/-- x without its lowest bit. -/
def hf (x : Nat) : Nat := dv 2 x

/-- bit i of x. -/
def bitN (x : Nat) : Nat → Bool
  | 0 => b0 x
  | i + 1 => bitN (hf x) i

def bv : Bool → Nat
  | true => 1
  | false => 0

theorem bv_lt (b : Bool) : bv b < 2 := by cases b <;> decide

/-- the bits of 2 a + b. -/
theorem b0_mk (a : Nat) (b : Bool) : b0 (2 * a + bv b) = b := by
  have h : md 2 (2 * a + bv b) = bv b := (md_unique (n := 2) (a := 2 * a + bv b) (bv_lt b) rfl).1
  unfold b0; rw [h]; cases b <;> rfl

theorem hf_mk (a : Nat) (b : Bool) : hf (2 * a + bv b) = a :=
  (md_unique (n := 2) (a := 2 * a + bv b) (bv_lt b) rfl).2

/-- every one of the n low bits of M is set in x. -/
def subB : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | n + 1, M, x => (!(b0 M) || b0 x) && subB n (hf M) (hf x)

/-- bitwise OR of the n low bits. -/
def orW : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, M, N => 2 * orW n (hf M) (hf N) + bv (b0 M || b0 N)

theorem sub_or_bit (m n x : Bool) : (!(m || n) || x) = ((!m || x) && (!n || x)) := by
  cases m <;> cases n <;> cases x <;> rfl

theorem and_swap (a b c d : Bool) : (a && b && (c && d)) = ((a && c) && (b && d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- **The product monomial is 1 exactly when both monomials are 1.** -/
theorem subB_orW : ∀ n M N x, subB n (orW n M N) x = (subB n M x && subB n N x)
  | 0, _, _, _ => rfl
  | n + 1, M, N, x => by
    show ((!(b0 (2 * orW n (hf M) (hf N) + bv (b0 M || b0 N))) || b0 x)
        && subB n (hf (2 * orW n (hf M) (hf N) + bv (b0 M || b0 N))) (hf x)) = _
    rw [b0_mk, hf_mk, subB_orW n (hf M) (hf N) (hf x), sub_or_bit]
    exact and_swap _ _ _ _

/-- integer combinations of monomials (masks). -/
abbrev PolM := List (Nat × Int)

def ind : Bool → Int
  | true => 1
  | false => 0

/-- the value of P at the input mask x (n variables). -/
def evalM (n : Nat) (x : Nat) : PolM → Int
  | [] => 0
  | t :: P => t.2 * ind (subB n t.1 x) + evalM n x P

/-- monomial t times every term of Q. -/
def mulT (n : Nat) (t : Nat × Int) : PolM → PolM
  | [] => []
  | u :: Q => (orW n t.1 u.1, t.2 * u.2) :: mulT n t Q

def mulM (n : Nat) : PolM → PolM → PolM
  | [], _ => []
  | t :: P, Q => mulT n t Q ++ mulM n P Q

theorem evalM_app (n x : Nat) : ∀ P Q : PolM, evalM n x (P ++ Q) = evalM n x P + evalM n x Q
  | [], Q => by show evalM n x Q = 0 + evalM n x Q; lib_int
  | t :: P, Q => by
    show t.2 * ind (subB n t.1 x) + evalM n x (P ++ Q) = t.2 * ind (subB n t.1 x) + evalM n x P + evalM n x Q
    rw [evalM_app n x P Q]; generalize t.2 * ind (subB n t.1 x) = a; generalize evalM n x P = b; lib_int

theorem ind_and (a b : Bool) : ind (a && b) = ind a * ind b := by cases a <;> cases b <;> rfl

theorem evalM_mulT (n x : Nat) (t : Nat × Int) : ∀ Q : PolM,
    evalM n x (mulT n t Q) = t.2 * ind (subB n t.1 x) * evalM n x Q
  | [] => by show (0 : Int) = _ * 0; lib_int
  | u :: Q => by
    show t.2 * u.2 * ind (subB n (orW n t.1 u.1) x) + evalM n x (mulT n t Q)
      = t.2 * ind (subB n t.1 x) * (u.2 * ind (subB n u.1 x) + evalM n x Q)
    rw [subB_orW, ind_and, evalM_mulT n x t Q]
    generalize t.2 = a; generalize u.2 = b; generalize ind (subB n t.1 x) = c
    generalize ind (subB n u.1 x) = d; generalize evalM n x Q = e; lib_int

/-- **Evaluation is multiplicative.** -/
theorem evalM_mulM (n x : Nat) : ∀ P Q : PolM, evalM n x (mulM n P Q) = evalM n x P * evalM n x Q
  | [], Q => by show (0 : Int) = 0 * evalM n x Q; lib_int
  | t :: P, Q => by
    show evalM n x (mulT n t Q ++ mulM n P Q) = (t.2 * ind (subB n t.1 x) + evalM n x P) * evalM n x Q
    rw [evalM_app, evalM_mulT, evalM_mulM n x P Q]
    generalize t.2 * ind (subB n t.1 x) = a; generalize evalM n x P = b; generalize evalM n x Q = c; lib_int

/-- list length (own recursion). -/
def lenM : PolM → Nat
  | [] => 0
  | _ :: P => lenM P + 1

theorem lenM_app : ∀ P Q : PolM, lenM (P ++ Q) = lenM P + lenM Q
  | [], Q => (Nat.zero_add _).symm
  | _ :: P, Q => by show lenM (P ++ Q) + 1 = lenM P + 1 + lenM Q; rw [lenM_app P Q]; lib_nat

theorem lenM_mulT (n : Nat) (t : Nat × Int) : ∀ Q : PolM, lenM (mulT n t Q) = lenM Q
  | [] => rfl
  | _ :: Q => congrArg (· + 1) (lenM_mulT n t Q)

/-- **The product has |P| · |Q| monomials.** -/
theorem lenM_mulM (n : Nat) : ∀ P Q : PolM, lenM (mulM n P Q) = lenM P * lenM Q
  | [], Q => (Nat.zero_mul _).symm
  | t :: P, Q => by
    show lenM (mulT n t Q ++ mulM n P Q) = (lenM P + 1) * lenM Q
    rw [lenM_app, lenM_mulT, lenM_mulM n P Q]; generalize lenM P = a; generalize lenM Q = b; lib_nat

theorem imp_of (m x : Bool) (h : (!m || x) = true) (hm : m = true) : x = true := by
  cases m <;> cases x <;> first | rfl | exact absurd hm (by decide) | exact absurd h (by decide)

theorem of_imp (m x : Bool) (h : m = true → x = true) : (!m || x) = true := by
  cases m <;> cases x <;> first | rfl | exact absurd (h rfl) (by decide)

theorem and_l (a b : Bool) (h : (a && b) = true) : a = true := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

theorem and_r (a b : Bool) (h : (a && b) = true) : b = true := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- **subB reads bits.** -/
theorem subB_bits : ∀ n M x, subB n M x = true → ∀ i, i < n → bitN M i = true → bitN x i = true
  | 0, _, _, _, i, hi, _ => absurd hi (Nat.not_lt_zero i)
  | n + 1, M, x, h, i, hi, hm => by
    have h1 := and_l _ _ h
    have h2 := and_r _ _ h
    match i, hi with
    | 0, _ => exact imp_of _ _ h1 hm
    | i + 1, hi => exact subB_bits n (hf M) (hf x) h2 i (Nat.lt_of_succ_lt_succ hi) hm

theorem bits_subB : ∀ n M x, (∀ i, i < n → bitN M i = true → bitN x i = true) → subB n M x = true
  | 0, _, _, _ => rfl
  | n + 1, M, x, h => by
    show ((!(b0 M) || b0 x) && subB n (hf M) (hf x)) = true
    rw [of_imp (b0 M) (b0 x) (h 0 (Nat.succ_pos n)), bits_subB n (hf M) (hf x) (fun i hi => h (i + 1) (Nat.succ_lt_succ hi))]; rfl

end LibAccMultilin


#print axioms LibAccMultilin.b0
#print axioms LibAccMultilin.hf
#print axioms LibAccMultilin.bitN
#print axioms LibAccMultilin.bv
#print axioms LibAccMultilin.bv_lt
#print axioms LibAccMultilin.b0_mk
#print axioms LibAccMultilin.hf_mk
#print axioms LibAccMultilin.subB
#print axioms LibAccMultilin.orW
#print axioms LibAccMultilin.sub_or_bit
#print axioms LibAccMultilin.and_swap
#print axioms LibAccMultilin.subB_orW
#print axioms LibAccMultilin.PolM
#print axioms LibAccMultilin.ind
#print axioms LibAccMultilin.evalM
#print axioms LibAccMultilin.mulT
#print axioms LibAccMultilin.mulM
#print axioms LibAccMultilin.evalM_app
#print axioms LibAccMultilin.ind_and
#print axioms LibAccMultilin.evalM_mulT
#print axioms LibAccMultilin.evalM_mulM
#print axioms LibAccMultilin.lenM
#print axioms LibAccMultilin.lenM_app
#print axioms LibAccMultilin.lenM_mulT
#print axioms LibAccMultilin.lenM_mulM
#print axioms LibAccMultilin.imp_of
#print axioms LibAccMultilin.of_imp
#print axioms LibAccMultilin.and_l
#print axioms LibAccMultilin.and_r
#print axioms LibAccMultilin.subB_bits
#print axioms LibAccMultilin.bits_subB
