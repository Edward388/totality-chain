/-
  lib/NewtonK1.lean — T46 shared library (G1024): Newton's first inequality for any number of variables.

  Commutative ring, lists l = [x₁, …, x_n]:
    s1 l = Σ x_i,  p2 l = Σ x_i²,  e2 l = Σ_{i<j} x_i x_j,  dd l = Σ_{i<j} (x_i − x_j)²
    sq_s1          s1² = p2 + 2 e2
    dd_identity    dd + 2 e2 + p2 = n · p2
  Ordered commutative ring (YMChain.ORing), no sign assumptions:
    dd_nonneg      0 ≤ dd
    newton_k1      for n = m + 1 variables: 2 (m+1) e2 ≤ m · s1²      (e₁²/C(n,1)² ≥ e₂/C(n,2))
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NewtonIneq3

namespace LibNewtonK1
open DetChain LibRing LibCS LibGron YMChain

variable {R : Type} (K : CRing R)

def s1 : List R → R
  | [] => K.zero
  | x :: l => K.add x (s1 l)

def p2 : List R → R
  | [] => K.zero
  | x :: l => K.add (K.mul x x) (p2 l)

def e2 : List R → R
  | [] => K.zero
  | x :: l => K.add (K.mul x (s1 K l)) (e2 l)

/-- Σ_{y ∈ l} (x − y)². -/
def dx (x : R) : List R → R
  | [] => K.zero
  | y :: l => K.add (K.mul (sub K x y) (sub K x y)) (dx x l)

def dd : List R → R
  | [] => K.zero
  | x :: l => K.add (dx K x l) (dd l)

theorem sq_s1 : ∀ l : List R, K.mul (s1 K l) (s1 K l) = K.add (p2 K l) (K.add (e2 K l) (e2 K l))
  | [] => by show K.mul K.zero K.zero = K.add K.zero (K.add K.zero K.zero); lib_ring
  | x :: l => by
    show K.mul (K.add x (s1 K l)) (K.add x (s1 K l))
      = K.add (K.add (K.mul x x) (p2 K l)) (K.add (K.add (K.mul x (s1 K l)) (e2 K l)) (K.add (K.mul x (s1 K l)) (e2 K l)))
    have ih := sq_s1 l
    have e : K.mul (K.add x (s1 K l)) (K.add x (s1 K l))
        = K.add (K.add (K.mul x x) (K.add (K.mul x (s1 K l)) (K.mul x (s1 K l)))) (K.mul (s1 K l) (s1 K l)) := by lib_ring
    rw [e, ih]; lib_ring

theorem dx_eq (x : R) : ∀ l : List R,
    dx K x l = K.add (K.add (K.mul (castN K l.length) (K.mul x x)) (K.neg (K.add (K.mul x (s1 K l)) (K.mul x (s1 K l))))) (p2 K l)
  | [] => by show K.zero = K.add (K.add (K.mul K.zero (K.mul x x)) (K.neg (K.add (K.mul x K.zero) (K.mul x K.zero)))) K.zero; lib_ring
  | y :: l => by
    show K.add (K.mul (sub K x y) (sub K x y)) (dx K x l)
      = K.add (K.add (K.mul (K.add K.one (castN K l.length)) (K.mul x x))
          (K.neg (K.add (K.mul x (K.add y (s1 K l))) (K.mul x (K.add y (s1 K l)))))) (K.add (K.mul y y) (p2 K l))
    rw [dx_eq x l]; lib_ring

theorem dd_identity : ∀ l : List R,
    K.add (K.add (dd K l) (K.add (e2 K l) (e2 K l))) (p2 K l) = K.mul (castN K l.length) (p2 K l)
  | [] => by show K.add (K.add K.zero (K.add K.zero K.zero)) K.zero = K.mul K.zero K.zero; lib_ring
  | x :: l => by
    show K.add (K.add (K.add (dx K x l) (dd K l)) (K.add (K.add (K.mul x (s1 K l)) (e2 K l)) (K.add (K.mul x (s1 K l)) (e2 K l))))
        (K.add (K.mul x x) (p2 K l))
      = K.mul (K.add K.one (castN K l.length)) (K.add (K.mul x x) (p2 K l))
    have ih := dd_identity l
    have e : K.add (K.add (K.add (dx K x l) (dd K l)) (K.add (K.add (K.mul x (s1 K l)) (e2 K l)) (K.add (K.mul x (s1 K l)) (e2 K l))))
        (K.add (K.mul x x) (p2 K l))
        = K.add (K.add (K.add (dx K x l) (K.add (K.mul x (s1 K l)) (K.mul x (s1 K l)))) (K.mul x x))
            (K.add (K.add (dd K l) (K.add (e2 K l) (e2 K l))) (p2 K l)) := by lib_ring
    rw [e, ih, dx_eq K x l]; lib_ring

variable (O : ORing K)

theorem dx_nonneg (x : R) : ∀ l : List R, O.le K.zero (dx K x l)
  | [] => O.le_refl _
  | y :: l => LibPascalLC.congr_le K O (show K.add K.zero K.zero = K.zero by lib_ring) rfl
      (O.add_le_add _ _ _ _ (by lib_o_sos K O [sub K x y] []) (dx_nonneg x l))

theorem dd_nonneg : ∀ l : List R, O.le K.zero (dd K l)
  | [] => O.le_refl _
  | x :: l => LibPascalLC.congr_le K O (show K.add K.zero K.zero = K.zero by lib_ring) rfl
      (O.add_le_add _ _ _ _ (dx_nonneg K O x l) (dd_nonneg l))

/-- **Newton's first inequality**: for m + 1 numbers, 2(m+1) e₂ ≤ m e₁². -/
theorem newton_k1 (m : Nat) (l : List R) (hl : l.length = m + 1) :
    O.le (K.mul (castN K (m + 1)) (K.add (e2 K l) (e2 K l))) (K.mul (castN K m) (K.mul (s1 K l) (s1 K l))) := by
  have id := dd_identity K l
  rw [hl] at id
  have hd := dd_nonneg K O l
  have h := O.add_le_add _ _ _ _ hd (O.le_refl (K.mul (castN K (m + 1)) (K.add (e2 K l) (e2 K l))))
  rw [sq_s1 K l]
  refine LibPascalLC.congr_le K O (by lib_ring) ?_ h
  -- dd = (m+1) p2 − p2 − 2 e2 = m p2 − 2 e2
  have e : dd K l = K.add (K.mul (castN K (m + 1)) (p2 K l)) (K.neg (K.add (K.add (e2 K l) (e2 K l)) (p2 K l))) := by
    rw [← id]; lib_ring
  rw [e]
  show K.add (K.add (K.mul (K.add K.one (castN K m)) (p2 K l)) (K.neg (K.add (K.add (e2 K l) (e2 K l)) (p2 K l))))
      (K.mul (K.add K.one (castN K m)) (K.add (e2 K l) (e2 K l)))
    = K.mul (castN K m) (K.add (p2 K l) (K.add (e2 K l) (e2 K l)))
  lib_ring

end LibNewtonK1

#print axioms LibNewtonK1.sq_s1
#print axioms LibNewtonK1.dx_eq
#print axioms LibNewtonK1.dd_identity
#print axioms LibNewtonK1.dd_nonneg
#print axioms LibNewtonK1.newton_k1

#print axioms LibNewtonK1.dx_nonneg
