/-
  lang/SCBExtMul — SC_MAP step S4b on the exterior model (the graded-commutative product of Λ^*(R^(2g)), the cup product
  of an abelian variety). A basis vector is a digit list (lang/SCBExtSl2: 0 = 1, 1 = x, 2 = y, 3 = x ∧ y in each of the
  g factors Λ^*(R^2)). One factor: e_a · e_b = pm a b · e_(pr a b) with x y = x ∧ y, y x = −x ∧ y, x x = y y = 0 (pm, pr);
  digit degrees dgd = 0, 1, 1, 2. On g factors the Koszul rule gives
      e_(a :: s) · e_(b :: t) = pm a b · (−1)^(deg s · deg b) · bmS s t · e_(pr a b :: bmL s t)      (bmS, bmL)
  Then the product is graded commutative:
      bmS t s = (−1)^(deg s · deg t) bmS s t,   bmL t s = bmL s t                         (bm_comm, bmL_comm)
  with the one-factor table (pm_comm, pr_comm) and the sign calculus (−1)^(m+n) = (−1)^m (−1)^n, (−1)^(n+n) = 1
  (par_add, par_two). Next: L = ω ∧ − on coefficient functions and associativity.
    par, par_add, par_sq, par_two, pm, pr, dgd, D, bmS, bmL, pm_comm, pr_comm, bm_comm, bmL_comm
  Lean 4 core plus lang/FrobTrace2 (for lib_ring, lib_nat); proofs by hand, no axioms.
-/
import lang.FrobTrace2
import lib.Semi

namespace SCBExtMul

open DetChain LibRing

/-- the degree of a digit. -/
def dgd : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 2
  | _ + 4 => 0

/-- the total degree of a digit list. -/
def D : List Nat → Nat
  | [] => 0
  | a :: s => dgd a + D s

def pr : Nat → Nat → Nat
  | 0, 0 => 0
  | 0, 1 => 1
  | 0, 2 => 2
  | 0, 3 => 3
  | 0, _ + 4 => 0
  | 1, 0 => 1
  | 1, 1 => 1
  | 1, 2 => 3
  | 1, 3 => 3
  | 1, _ + 4 => 0
  | 2, 0 => 2
  | 2, 1 => 3
  | 2, 2 => 2
  | 2, 3 => 3
  | 2, _ + 4 => 0
  | 3, 0 => 3
  | 3, 1 => 3
  | 3, 2 => 3
  | 3, 3 => 3
  | 3, _ + 4 => 0
  | _ + 4, 0 => 0
  | _ + 4, 1 => 0
  | _ + 4, 2 => 0
  | _ + 4, 3 => 0
  | _ + 4, _ + 4 => 0

/-- the digit list of a product. -/
def bmL : List Nat → List Nat → List Nat
  | [], [] => []
  | [], _ :: _ => []
  | _ :: _, [] => []
  | a :: s, b :: t => pr a b :: bmL s t

theorem pr_comm : ∀ a b : Nat, pr b a = pr a b
  | 0, 0 => rfl
  | 0, 1 => rfl
  | 0, 2 => rfl
  | 0, 3 => rfl
  | 0, _ + 4 => rfl
  | 1, 0 => rfl
  | 1, 1 => rfl
  | 1, 2 => rfl
  | 1, 3 => rfl
  | 1, _ + 4 => rfl
  | 2, 0 => rfl
  | 2, 1 => rfl
  | 2, 2 => rfl
  | 2, 3 => rfl
  | 2, _ + 4 => rfl
  | 3, 0 => rfl
  | 3, 1 => rfl
  | 3, 2 => rfl
  | 3, 3 => rfl
  | 3, _ + 4 => rfl
  | _ + 4, 0 => rfl
  | _ + 4, 1 => rfl
  | _ + 4, 2 => rfl
  | _ + 4, 3 => rfl
  | _ + 4, _ + 4 => rfl

theorem bmL_comm : ∀ s t : List Nat, bmL t s = bmL s t
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: s, b :: t => by
    show pr b a :: bmL t s = pr a b :: bmL s t
    rw [pr_comm a b, bmL_comm s t]

section
variable {R : Type} (K : CRing R)

/-- (−1)^n. -/
def par : Nat → R
  | 0 => K.one
  | n + 1 => K.neg (par n)

theorem par_add (m : Nat) : ∀ n, par K (m + n) = K.mul (par K m) (par K n)
  | 0 => by
    show par K m = K.mul (par K m) K.one
    lib_ring
  | n + 1 => by
    show K.neg (par K (m + n)) = K.mul (par K m) (K.neg (par K n))
    rw [par_add m n]
    lib_ring

theorem par_sq : ∀ n, K.mul (par K n) (par K n) = K.one
  | 0 => by
    show K.mul K.one K.one = K.one
    lib_ring
  | n + 1 => by
    show K.mul (K.neg (par K n)) (K.neg (par K n)) = K.one
    refine Eq.trans ?_ (par_sq n)
    lib_ring

theorem par_two (n : Nat) : par K (n + n) = K.one := by
  rw [par_add K n n]
  exact par_sq K n

/-- the one-factor sign. -/
def pm : Nat → Nat → R
  | 0, 0 => K.one
  | 0, 1 => K.one
  | 0, 2 => K.one
  | 0, 3 => K.one
  | 0, _ + 4 => K.zero
  | 1, 0 => K.one
  | 1, 1 => K.zero
  | 1, 2 => K.one
  | 1, 3 => K.zero
  | 1, _ + 4 => K.zero
  | 2, 0 => K.one
  | 2, 1 => K.neg K.one
  | 2, 2 => K.zero
  | 2, 3 => K.zero
  | 2, _ + 4 => K.zero
  | 3, 0 => K.one
  | 3, 1 => K.zero
  | 3, 2 => K.zero
  | 3, 3 => K.zero
  | 3, _ + 4 => K.zero
  | _ + 4, 0 => K.zero
  | _ + 4, 1 => K.zero
  | _ + 4, 2 => K.zero
  | _ + 4, 3 => K.zero
  | _ + 4, _ + 4 => K.zero

/-- the coefficient of a product of two basis vectors (Koszul rule). -/
def bmS : List Nat → List Nat → R
  | [], [] => K.one
  | [], _ :: _ => K.zero
  | _ :: _, [] => K.zero
  | a :: s, b :: t => K.mul (K.mul (pm K a b) (par K (D s * dgd b))) (bmS s t)

theorem pm_comm : ∀ a b : Nat, pm K b a = K.mul (par K (dgd a * dgd b)) (pm K a b)
  | 0, 0 => show K.one = K.mul (K.one) (K.one) from by lib_ring
  | 0, 1 => show K.one = K.mul (K.one) (K.one) from by lib_ring
  | 0, 2 => show K.one = K.mul (K.one) (K.one) from by lib_ring
  | 0, 3 => show K.one = K.mul (K.one) (K.one) from by lib_ring
  | 0, _ + 4 => show K.zero = K.mul (K.one) (K.zero) from by lib_ring
  | 1, 0 => show K.one = K.mul (K.one) (K.one) from by lib_ring
  | 1, 1 => show K.zero = K.mul (K.neg (K.one)) (K.zero) from by lib_ring
  | 1, 2 => show K.neg K.one = K.mul (K.neg (K.one)) (K.one) from by lib_ring
  | 1, 3 => show K.zero = K.mul (K.neg (K.neg (K.one))) (K.zero) from by lib_ring
  | 1, _ + 4 => show K.zero = K.mul (K.one) (K.zero) from by lib_ring
  | 2, 0 => show K.one = K.mul (K.one) (K.one) from by lib_ring
  | 2, 1 => show K.one = K.mul (K.neg (K.one)) (K.neg K.one) from by lib_ring
  | 2, 2 => show K.zero = K.mul (K.neg (K.one)) (K.zero) from by lib_ring
  | 2, 3 => show K.zero = K.mul (K.neg (K.neg (K.one))) (K.zero) from by lib_ring
  | 2, _ + 4 => show K.zero = K.mul (K.one) (K.zero) from by lib_ring
  | 3, 0 => show K.one = K.mul (K.one) (K.one) from by lib_ring
  | 3, 1 => show K.zero = K.mul (K.neg (K.neg (K.one))) (K.zero) from by lib_ring
  | 3, 2 => show K.zero = K.mul (K.neg (K.neg (K.one))) (K.zero) from by lib_ring
  | 3, 3 => show K.zero = K.mul (K.neg (K.neg (K.neg (K.neg (K.one))))) (K.zero) from by lib_ring
  | 3, _ + 4 => show K.zero = K.mul (K.one) (K.zero) from by lib_ring
  | _ + 4, 0 => show K.zero = K.mul (K.one) (K.zero) from by lib_ring
  | _ + 4, 1 => show K.zero = K.mul (K.one) (K.zero) from by lib_ring
  | _ + 4, 2 => show K.zero = K.mul (K.one) (K.zero) from by lib_ring
  | _ + 4, 3 => show K.zero = K.mul (K.one) (K.zero) from by lib_ring
  | _ + 4, _ + 4 => show K.zero = K.mul (K.one) (K.zero) from by lib_ring

/-- **graded commutativity of the exterior product.** -/
theorem bm_comm : ∀ s t : List Nat, bmS K t s = K.mul (par K (D s * D t)) (bmS K s t)
  | [], [] => by
    show K.one = K.mul K.one K.one
    lib_ring
  | [], _ :: _ => by
    show K.zero = K.mul (par K (D [] * D (_ :: _))) K.zero
    lib_ring
  | _ :: _, [] => by
    show K.zero = K.mul (par K (D (_ :: _) * D [])) K.zero
    lib_ring
  | a :: s, b :: t => by
    have ih := bm_comm s t
    have hp := pm_comm K a b
    have hN : (dgd a * dgd b + D t * dgd a + D s * D t) + (D s * dgd b + D s * dgd b)
        = (dgd a + D s) * (dgd b + D t) + D s * dgd b := by lib_nat
    have p1 : par K ((dgd a * dgd b + D t * dgd a + D s * D t) + (D s * dgd b + D s * dgd b))
        = K.mul (K.mul (K.mul (par K (dgd a * dgd b)) (par K (D t * dgd a))) (par K (D s * D t))) K.one := by
      rw [par_add K (dgd a * dgd b + D t * dgd a + D s * D t) (D s * dgd b + D s * dgd b), par_two K (D s * dgd b),
        par_add K (dgd a * dgd b + D t * dgd a) (D s * D t), par_add K (dgd a * dgd b) (D t * dgd a)]
    rw [hN, par_add K ((dgd a + D s) * (dgd b + D t)) (D s * dgd b)] at p1
    show K.mul (K.mul (pm K b a) (par K (D t * dgd a))) (bmS K t s)
      = K.mul (par K ((dgd a + D s) * (dgd b + D t))) (K.mul (K.mul (pm K a b) (par K (D s * dgd b))) (bmS K s t))
    rw [ih, hp]
    have e : K.mul (par K ((dgd a + D s) * (dgd b + D t))) (K.mul (K.mul (pm K a b) (par K (D s * dgd b))) (bmS K s t))
        = K.mul (K.mul (par K ((dgd a + D s) * (dgd b + D t))) (par K (D s * dgd b))) (K.mul (pm K a b) (bmS K s t)) := by
      lib_ring
    rw [e, p1]
    lib_ring

end

end SCBExtMul

#print axioms SCBExtMul.dgd
#print axioms SCBExtMul.D
#print axioms SCBExtMul.pr
#print axioms SCBExtMul.bmL
#print axioms SCBExtMul.pr_comm
#print axioms SCBExtMul.bmL_comm
#print axioms SCBExtMul.par
#print axioms SCBExtMul.par_add
#print axioms SCBExtMul.par_sq
#print axioms SCBExtMul.par_two
#print axioms SCBExtMul.pm
#print axioms SCBExtMul.bmS
#print axioms SCBExtMul.pm_comm
#print axioms SCBExtMul.bm_comm
