/-
  lib/acc/AccSqZero.lean — T46 shared library, P vs NP cell 5' (round 575, Yu ladder Y1). The algebra
  A^n = R[x_0..x_{n-1}] / (x_i^2) over a commutative ring R, built as nested pairs: A^0 = R, A^{n+1} = A^n x A^n
  (f = (E f, d f), f = E f + x_n * d f), product (a, b)(c, d) = (ac, ad + bc) since x_n^2 = 0 (sqR: a CRing at every
  level). Variables var n i, elimination Ex n i and derivative Dx n i (quotient and remainder of division by x_i), with
  Ex(fg) = Ex f Ex g, Dx(fg) = Dx f Ex g + Dx g Ex f, f = Ex f + x_i Dx f and x_i^2 = 0.
    pairRing, Sq, sqR, cst, var, Ex, Dx, Ex_mul, Dx_mul, split, var_sq
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.RingTac
namespace LibAccSqZero
set_option autoImplicit false
open DetChain

section Pair
variable {S : Type} (K : CRing S)

/-- The ring S[x]/(x^2) on pairs (a, b) = a + b x. -/
def pairRing : CRing (S × S) where
  add := fun p q => (K.add p.1 q.1, K.add p.2 q.2)
  mul := fun p q => (K.mul p.1 q.1, K.add (K.mul p.1 q.2) (K.mul p.2 q.1))
  neg := fun p => (K.neg p.1, K.neg p.2)
  zero := (K.zero, K.zero)
  one := (K.one, K.zero)
  add_assoc := fun p q r => by
    show (K.add (K.add p.1 q.1) r.1, K.add (K.add p.2 q.2) r.2) = (K.add p.1 (K.add q.1 r.1), K.add p.2 (K.add q.2 r.2))
    rw [K.add_assoc, K.add_assoc]
  add_comm := fun p q => by
    show (K.add p.1 q.1, K.add p.2 q.2) = (K.add q.1 p.1, K.add q.2 p.2)
    rw [K.add_comm p.1, K.add_comm p.2]
  zero_add := fun p => by
    show (K.add K.zero p.1, K.add K.zero p.2) = p
    rw [K.zero_add, K.zero_add]
  add_neg := fun p => by
    show (K.add p.1 (K.neg p.1), K.add p.2 (K.neg p.2)) = (K.zero, K.zero)
    rw [K.add_neg, K.add_neg]
  mul_assoc := fun p q r => by
    show (K.mul (K.mul p.1 q.1) r.1, K.add (K.mul (K.mul p.1 q.1) r.2) (K.mul (K.add (K.mul p.1 q.2) (K.mul p.2 q.1)) r.1))
      = (K.mul p.1 (K.mul q.1 r.1), K.add (K.mul p.1 (K.add (K.mul q.1 r.2) (K.mul q.2 r.1))) (K.mul p.2 (K.mul q.1 r.1)))
    have e1 : K.mul (K.mul p.1 q.1) r.1 = K.mul p.1 (K.mul q.1 r.1) := by lib_ring
    have e2 : K.add (K.mul (K.mul p.1 q.1) r.2) (K.mul (K.add (K.mul p.1 q.2) (K.mul p.2 q.1)) r.1)
        = K.add (K.mul p.1 (K.add (K.mul q.1 r.2) (K.mul q.2 r.1))) (K.mul p.2 (K.mul q.1 r.1)) := by lib_ring
    rw [e1, e2]
  mul_comm := fun p q => by
    show (K.mul p.1 q.1, K.add (K.mul p.1 q.2) (K.mul p.2 q.1)) = (K.mul q.1 p.1, K.add (K.mul q.1 p.2) (K.mul q.2 p.1))
    have e1 : K.mul p.1 q.1 = K.mul q.1 p.1 := by lib_ring
    have e2 : K.add (K.mul p.1 q.2) (K.mul p.2 q.1) = K.add (K.mul q.1 p.2) (K.mul q.2 p.1) := by lib_ring
    rw [e1, e2]
  one_mul := fun p => by
    show (K.mul K.one p.1, K.add (K.mul K.one p.2) (K.mul K.zero p.1)) = p
    have e1 : K.mul K.one p.1 = p.1 := by lib_ring
    have e2 : K.add (K.mul K.one p.2) (K.mul K.zero p.1) = p.2 := by lib_ring
    rw [e1, e2]
  distrib := fun p q r => by
    show (K.mul p.1 (K.add q.1 r.1), K.add (K.mul p.1 (K.add q.2 r.2)) (K.mul p.2 (K.add q.1 r.1)))
      = (K.add (K.mul p.1 q.1) (K.mul p.1 r.1),
         K.add (K.add (K.mul p.1 q.2) (K.mul p.2 q.1)) (K.add (K.mul p.1 r.2) (K.mul p.2 r.1)))
    have e1 : K.mul p.1 (K.add q.1 r.1) = K.add (K.mul p.1 q.1) (K.mul p.1 r.1) := by lib_ring
    have e2 : K.add (K.mul p.1 (K.add q.2 r.2)) (K.mul p.2 (K.add q.1 r.1))
        = K.add (K.add (K.mul p.1 q.2) (K.mul p.2 q.1)) (K.add (K.mul p.1 r.2) (K.mul p.2 r.1)) := by lib_ring
    rw [e1, e2]

end Pair

variable {R : Type}

/-- Carrier of A^n. -/
def Sq (R : Type) : Nat → Type
  | 0 => R
  | n + 1 => Sq R n × Sq R n

/-- The ring A^n. -/
def sqR (K : CRing R) : (n : Nat) → CRing (Sq R n)
  | 0 => K
  | n + 1 => pairRing (sqR K n)

/-- Constants. -/
def cst (K : CRing R) (c : R) : (n : Nat) → Sq R n
  | 0 => c
  | n + 1 => (cst K c n, (sqR K n).zero)

/-- The variable x_i in A^n (zero if i >= n). -/
def var (K : CRing R) : (n : Nat) → Nat → Sq R n
  | 0, _ => K.zero
  | n + 1, i => cond (Nat.beq i n) ((sqR K n).zero, (sqR K n).one) (var K n i, (sqR K n).zero)

/-- Remainder of division by x_i (the terms without x_i). -/
def Ex (K : CRing R) : (n : Nat) → Nat → Sq R n → Sq R n
  | 0, _, f => f
  | n + 1, i, f => cond (Nat.beq i n) (f.1, (sqR K n).zero) (Ex K n i f.1, Ex K n i f.2)

/-- Quotient of division by x_i. -/
def Dx (K : CRing R) : (n : Nat) → Nat → Sq R n → Sq R n
  | 0, _, _ => K.zero
  | n + 1, i, f => cond (Nat.beq i n) (f.2, (sqR K n).zero) (Dx K n i f.1, Dx K n i f.2)

theorem beq_self' : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => beq_self' n

theorem Ex_zero (K : CRing R) : ∀ n i, Ex K n i (sqR K n).zero = (sqR K n).zero
  | 0, _ => rfl
  | n + 1, i => by
    show cond (Nat.beq i n) ((sqR K n).zero, (sqR K n).zero) (Ex K n i (sqR K n).zero, Ex K n i (sqR K n).zero) = ((sqR K n).zero, (sqR K n).zero)
    cases Nat.beq i n
    · rw [Ex_zero K n i]; rfl
    · rfl

theorem Dx_zero (K : CRing R) : ∀ n i, Dx K n i (sqR K n).zero = (sqR K n).zero
  | 0, _ => rfl
  | n + 1, i => by
    show cond (Nat.beq i n) ((sqR K n).zero, (sqR K n).zero) (Dx K n i (sqR K n).zero, Dx K n i (sqR K n).zero) = ((sqR K n).zero, (sqR K n).zero)
    cases Nat.beq i n
    · rw [Dx_zero K n i]; rfl
    · rfl

theorem Ex_add (K : CRing R) : ∀ n i (f g : Sq R n), Ex K n i ((sqR K n).add f g) = (sqR K n).add (Ex K n i f) (Ex K n i g)
  | 0, _, _, _ => rfl
  | n + 1, i, f, g => by
    show cond (Nat.beq i n) (((sqR K n).add f.1 g.1), (sqR K n).zero)
        (Ex K n i ((sqR K n).add f.1 g.1), Ex K n i ((sqR K n).add f.2 g.2))
      = (pairRing (sqR K n)).add (cond (Nat.beq i n) (f.1, (sqR K n).zero) (Ex K n i f.1, Ex K n i f.2))
          (cond (Nat.beq i n) (g.1, (sqR K n).zero) (Ex K n i g.1, Ex K n i g.2))
    cases Nat.beq i n
    · show _ = ((sqR K n).add (Ex K n i f.1) (Ex K n i g.1), (sqR K n).add (Ex K n i f.2) (Ex K n i g.2))
      rw [Ex_add K n i f.1 g.1, Ex_add K n i f.2 g.2]
      try rfl
    · show _ = ((sqR K n).add f.1 g.1, (sqR K n).add (sqR K n).zero (sqR K n).zero)
      rw [(sqR K n).zero_add]
      try rfl

theorem Dx_add (K : CRing R) : ∀ n i (f g : Sq R n), Dx K n i ((sqR K n).add f g) = (sqR K n).add (Dx K n i f) (Dx K n i g)
  | 0, _, _, _ => by show K.zero = K.add K.zero K.zero; rw [K.zero_add]
  | n + 1, i, f, g => by
    show cond (Nat.beq i n) (((sqR K n).add f.2 g.2), (sqR K n).zero)
        (Dx K n i ((sqR K n).add f.1 g.1), Dx K n i ((sqR K n).add f.2 g.2))
      = (pairRing (sqR K n)).add (cond (Nat.beq i n) (f.2, (sqR K n).zero) (Dx K n i f.1, Dx K n i f.2))
          (cond (Nat.beq i n) (g.2, (sqR K n).zero) (Dx K n i g.1, Dx K n i g.2))
    cases Nat.beq i n
    · show _ = ((sqR K n).add (Dx K n i f.1) (Dx K n i g.1), (sqR K n).add (Dx K n i f.2) (Dx K n i g.2))
      rw [Dx_add K n i f.1 g.1, Dx_add K n i f.2 g.2]
      try rfl
    · show _ = ((sqR K n).add f.2 g.2, (sqR K n).add (sqR K n).zero (sqR K n).zero)
      rw [(sqR K n).zero_add]
      try rfl

/-- **Ex is multiplicative.** -/
theorem Ex_mul (K : CRing R) : ∀ n i (f g : Sq R n), Ex K n i ((sqR K n).mul f g) = (sqR K n).mul (Ex K n i f) (Ex K n i g)
  | 0, _, _, _ => rfl
  | n + 1, i, f, g => by
    let A := sqR K n
    show cond (Nat.beq i n) (A.mul f.1 g.1, A.zero)
        (Ex K n i (A.mul f.1 g.1), Ex K n i (A.add (A.mul f.1 g.2) (A.mul f.2 g.1)))
      = (pairRing A).mul (cond (Nat.beq i n) (f.1, A.zero) (Ex K n i f.1, Ex K n i f.2))
          (cond (Nat.beq i n) (g.1, A.zero) (Ex K n i g.1, Ex K n i g.2))
    cases Nat.beq i n
    · show _ = (A.mul (Ex K n i f.1) (Ex K n i g.1),
          A.add (A.mul (Ex K n i f.1) (Ex K n i g.2)) (A.mul (Ex K n i f.2) (Ex K n i g.1)))
      rw [Ex_mul K n i f.1 g.1, Ex_add, Ex_mul K n i f.1 g.2, Ex_mul K n i f.2 g.1]
      try rfl
    · show _ = (A.mul f.1 g.1, A.add (A.mul f.1 A.zero) (A.mul A.zero g.1))
      have e : A.add (A.mul f.1 A.zero) (A.mul A.zero g.1) = A.zero := by lib_ring
      rw [e]
      try rfl

/-- **Leibniz rule for Dx.** -/
theorem Dx_mul (K : CRing R) : ∀ n i (f g : Sq R n),
    Dx K n i ((sqR K n).mul f g) = (sqR K n).add ((sqR K n).mul (Dx K n i f) (Ex K n i g)) ((sqR K n).mul (Dx K n i g) (Ex K n i f))
  | 0, _, f, g => by show K.zero = K.add (K.mul K.zero g) (K.mul K.zero f); lib_ring
  | n + 1, i, f, g => by
    let A := sqR K n
    show cond (Nat.beq i n) (A.add (A.mul f.1 g.2) (A.mul f.2 g.1), A.zero)
        (Dx K n i (A.mul f.1 g.1), Dx K n i (A.add (A.mul f.1 g.2) (A.mul f.2 g.1)))
      = (pairRing A).add ((pairRing A).mul (cond (Nat.beq i n) (f.2, A.zero) (Dx K n i f.1, Dx K n i f.2))
            (cond (Nat.beq i n) (g.1, A.zero) (Ex K n i g.1, Ex K n i g.2)))
          ((pairRing A).mul (cond (Nat.beq i n) (g.2, A.zero) (Dx K n i g.1, Dx K n i g.2))
            (cond (Nat.beq i n) (f.1, A.zero) (Ex K n i f.1, Ex K n i f.2)))
    cases Nat.beq i n
    · show _ = (A.add (A.mul (Dx K n i f.1) (Ex K n i g.1)) (A.mul (Dx K n i g.1) (Ex K n i f.1)),
          A.add (A.add (A.mul (Dx K n i f.1) (Ex K n i g.2)) (A.mul (Dx K n i f.2) (Ex K n i g.1)))
                (A.add (A.mul (Dx K n i g.1) (Ex K n i f.2)) (A.mul (Dx K n i g.2) (Ex K n i f.1))))
      rw [Dx_mul K n i f.1 g.1, Dx_add, Dx_mul K n i f.1 g.2, Dx_mul K n i f.2 g.1]
      try rfl
      have e : A.add (A.add (A.mul (Dx K n i f.1) (Ex K n i g.2)) (A.mul (Dx K n i g.2) (Ex K n i f.1)))
            (A.add (A.mul (Dx K n i f.2) (Ex K n i g.1)) (A.mul (Dx K n i g.1) (Ex K n i f.2)))
          = A.add (A.add (A.mul (Dx K n i f.1) (Ex K n i g.2)) (A.mul (Dx K n i f.2) (Ex K n i g.1)))
                (A.add (A.mul (Dx K n i g.1) (Ex K n i f.2)) (A.mul (Dx K n i g.2) (Ex K n i f.1))) := by lib_ring
      rw [e]
      try rfl
    · show _ = (A.add (A.mul f.2 g.1) (A.mul g.2 f.1),
          A.add (A.add (A.mul f.2 A.zero) (A.mul A.zero g.1)) (A.add (A.mul g.2 A.zero) (A.mul A.zero f.1)))
      have e1 : A.add (A.mul f.1 g.2) (A.mul f.2 g.1) = A.add (A.mul f.2 g.1) (A.mul g.2 f.1) := by lib_ring
      have e2 : A.add (A.add (A.mul f.2 A.zero) (A.mul A.zero g.1)) (A.add (A.mul g.2 A.zero) (A.mul A.zero f.1)) = A.zero := by lib_ring
      rw [e1, e2]
      try rfl

theorem beq_of_eq {a b : Nat} (h : a = b) : Nat.beq a b = true := by rw [h]; exact beq_self' b

/-- **Division by x_i:** f = Ex f + x_i Dx f (for i < n). -/
theorem split (K : CRing R) : ∀ n i, i < n → ∀ f : Sq R n,
    f = (sqR K n).add (Ex K n i f) ((sqR K n).mul (var K n i) (Dx K n i f))
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, i, h, f => by
    let A := sqR K n
    show f = (pairRing A).add (cond (Nat.beq i n) (f.1, A.zero) (Ex K n i f.1, Ex K n i f.2))
      ((pairRing A).mul (cond (Nat.beq i n) (A.zero, A.one) (var K n i, A.zero))
        (cond (Nat.beq i n) (f.2, A.zero) (Dx K n i f.1, Dx K n i f.2)))
    cases e : Nat.beq i n
    · have l : i < n := match Nat.lt_or_ge i n with
        | Or.inl q => q
        | Or.inr q => absurd (LibAccSqZero.beq_of_eq (Nat.le_antisymm (Nat.le_of_lt_succ h) q)) (by rw [e]; exact Bool.noConfusion)
      show f = (A.add (Ex K n i f.1) (A.mul (var K n i) (Dx K n i f.1)),
        A.add (Ex K n i f.2) (A.add (A.mul (var K n i) (Dx K n i f.2)) (A.mul A.zero (Dx K n i f.1))))
      have e2 : A.add (Ex K n i f.2) (A.add (A.mul (var K n i) (Dx K n i f.2)) (A.mul A.zero (Dx K n i f.1)))
          = A.add (Ex K n i f.2) (A.mul (var K n i) (Dx K n i f.2)) := by lib_ring
      rw [e2, ← split K n i l f.1, ← split K n i l f.2]
      try rfl
    · show f = (A.add f.1 (A.mul A.zero f.2), A.add A.zero (A.add (A.mul A.zero A.zero) (A.mul A.one f.2)))
      have e1 : A.add f.1 (A.mul A.zero f.2) = f.1 := by lib_ring
      have e2 : A.add A.zero (A.add (A.mul A.zero A.zero) (A.mul A.one f.2)) = f.2 := by lib_ring
      rw [e1, e2]
      try rfl

/-- **x_i^2 = 0.** -/
theorem var_sq (K : CRing R) : ∀ n i, (sqR K n).mul (var K n i) (var K n i) = (sqR K n).zero
  | 0, _ => by show K.mul K.zero K.zero = K.zero; lib_ring
  | n + 1, i => by
    let A := sqR K n
    show (pairRing A).mul (cond (Nat.beq i n) (A.zero, A.one) (var K n i, A.zero))
      (cond (Nat.beq i n) (A.zero, A.one) (var K n i, A.zero)) = (A.zero, A.zero)
    cases Nat.beq i n
    · show (A.mul (var K n i) (var K n i), A.add (A.mul (var K n i) A.zero) (A.mul A.zero (var K n i))) = (A.zero, A.zero)
      have e : A.add (A.mul (var K n i) A.zero) (A.mul A.zero (var K n i)) = A.zero := by lib_ring
      rw [var_sq K n i, e]
    · show (A.mul A.zero A.zero, A.add (A.mul A.zero A.one) (A.mul A.one A.zero)) = (A.zero, A.zero)
      have e1 : A.mul A.zero A.zero = A.zero := by lib_ring
      have e2 : A.add (A.mul A.zero A.one) (A.mul A.one A.zero) = A.zero := by lib_ring
      rw [e1, e2]

end LibAccSqZero

#print axioms LibAccSqZero.pairRing
#print axioms LibAccSqZero.sqR
#print axioms LibAccSqZero.cst
#print axioms LibAccSqZero.var
#print axioms LibAccSqZero.Ex
#print axioms LibAccSqZero.Dx
#print axioms LibAccSqZero.Ex_zero
#print axioms LibAccSqZero.Dx_zero
#print axioms LibAccSqZero.Ex_add
#print axioms LibAccSqZero.Dx_add
#print axioms LibAccSqZero.Ex_mul
#print axioms LibAccSqZero.Dx_mul
#print axioms LibAccSqZero.split
#print axioms LibAccSqZero.var_sq
#print axioms LibAccSqZero.beq_self'
#print axioms LibAccSqZero.beq_of_eq
