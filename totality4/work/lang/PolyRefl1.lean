/-
  lang/PolyRefl1 — reflective polynomial identities, part 1 (data and evaluation). A monomial is an exponent list
  [e_0, e_1, …] (variable i to the power e_i), a polynomial with natural coefficients is a list of (coefficient,
  monomial) pairs. In any commutative ring with an assignment env of the variables:
      evalMono (monoMul s t) = evalMono s · evalMono t                                      (evalMono_mul)
      evalNP (p ++ q) = evalNP p + evalNP q,  evalNP (mulNP p q) = evalNP p · evalNP q        (evalNP_append, evalNP_mul)
  with ofN, pw ring-homomorphic in the exponent and the coefficient (ofN_add, ofN_mul, pw_add). Part of the route (c)
  to identities too large for lib_ring (the 16,837-term associativity identity of the chord law, LANGLANDS_LOG
  2026-12-23): normal forms are compared by rfl on concrete data, soundness is proved here by structural recursion.
    ofN, ofN_add, ofN_mul, pw, pw_add, evalMono, monoMul, evalMono_mul, evalNP, evalNP_append, mulT, evalNP_mulT,
    mulNP, evalNP_mul
  Lean 4 core plus lang/FrobTrace2 (for lib_ring); proofs by hand, no axioms.
-/
import lang.FrobTrace2

namespace PolyRefl1

open DetChain LibRing

/-- the exponentwise sum of two monomials. -/
def monoMul : List Nat → List Nat → List Nat
  | [], t => t
  | a :: s, [] => a :: s
  | a :: s, b :: t => (a + b) :: monoMul s t

/-- term times polynomial. -/
def mulT (c : Nat) (m : List Nat) : List (Nat × List Nat) → List (Nat × List Nat)
  | [] => []
  | (c', m') :: q => (c * c', monoMul m m') :: mulT c m q

/-- polynomial product. -/
def mulNP : List (Nat × List Nat) → List (Nat × List Nat) → List (Nat × List Nat)
  | [], _ => []
  | (c, m) :: p, q => mulT c m q ++ mulNP p q

section
variable {R : Type} (K : CRing R)

def ofN : Nat → R
  | 0 => K.zero
  | n + 1 => K.add (ofN n) K.one

theorem ofN_add (a : Nat) : ∀ b, ofN K (a + b) = K.add (ofN K a) (ofN K b)
  | 0 => by
    show ofN K a = K.add (ofN K a) K.zero
    lib_ring
  | b + 1 => by
    show K.add (ofN K (a + b)) K.one = K.add (ofN K a) (K.add (ofN K b) K.one)
    rw [ofN_add a b]
    lib_ring

theorem ofN_mul (a : Nat) : ∀ b, ofN K (a * b) = K.mul (ofN K a) (ofN K b)
  | 0 => by
    show K.zero = K.mul (ofN K a) K.zero
    lib_ring
  | b + 1 => by
    show ofN K (a * b + a) = K.mul (ofN K a) (K.add (ofN K b) K.one)
    rw [ofN_add K (a * b) a, ofN_mul a b]
    lib_ring

/-- x^n. -/
def pw (x : R) : Nat → R
  | 0 => K.one
  | n + 1 => K.mul (pw x n) x

theorem pw_add (x : R) (a : Nat) : ∀ b, pw K x (a + b) = K.mul (pw K x a) (pw K x b)
  | 0 => by
    show pw K x a = K.mul (pw K x a) K.one
    lib_ring
  | b + 1 => by
    show K.mul (pw K x (a + b)) x = K.mul (pw K x a) (K.mul (pw K x b) x)
    rw [pw_add x a b]
    lib_ring

/-- the value of a monomial whose first exponent belongs to variable i. -/
def evalMono (env : Nat → R) : Nat → List Nat → R
  | _, [] => K.one
  | i, e :: es => K.mul (pw K (env i) e) (evalMono env (i + 1) es)

theorem evalMono_mul (env : Nat → R) : ∀ (i : Nat) (s t : List Nat),
    evalMono K env i (monoMul s t) = K.mul (evalMono K env i s) (evalMono K env i t)
  | _, [], t => by
    show evalMono K env _ t = K.mul K.one (evalMono K env _ t)
    lib_ring
  | i, a :: s, [] => by
    show evalMono K env i (a :: s) = K.mul (evalMono K env i (a :: s)) K.one
    lib_ring
  | i, a :: s, b :: t => by
    show K.mul (pw K (env i) (a + b)) (evalMono K env (i + 1) (monoMul s t))
      = K.mul (K.mul (pw K (env i) a) (evalMono K env (i + 1) s)) (K.mul (pw K (env i) b) (evalMono K env (i + 1) t))
    rw [pw_add K (env i) a b, evalMono_mul env (i + 1) s t]
    lib_ring

/-- the value of a polynomial with natural coefficients. -/
def evalNP (env : Nat → R) : List (Nat × List Nat) → R
  | [] => K.zero
  | (c, m) :: p => K.add (K.mul (ofN K c) (evalMono K env 0 m)) (evalNP env p)

theorem evalNP_append (env : Nat → R) : ∀ p q : List (Nat × List Nat),
    evalNP K env (p ++ q) = K.add (evalNP K env p) (evalNP K env q)
  | [], q => by
    show evalNP K env q = K.add K.zero (evalNP K env q)
    lib_ring
  | (c, m) :: p, q => by
    show K.add (K.mul (ofN K c) (evalMono K env 0 m)) (evalNP K env (p ++ q))
      = K.add (K.add (K.mul (ofN K c) (evalMono K env 0 m)) (evalNP K env p)) (evalNP K env q)
    rw [evalNP_append env p q]
    lib_ring

theorem evalNP_mulT (env : Nat → R) (c : Nat) (m : List Nat) : ∀ q : List (Nat × List Nat),
    evalNP K env (mulT c m q) = K.mul (K.mul (ofN K c) (evalMono K env 0 m)) (evalNP K env q)
  | [] => by
    show K.zero = K.mul (K.mul (ofN K c) (evalMono K env 0 m)) K.zero
    lib_ring
  | (c', m') :: q => by
    show K.add (K.mul (ofN K (c * c')) (evalMono K env 0 (monoMul m m'))) (evalNP K env (mulT c m q))
      = K.mul (K.mul (ofN K c) (evalMono K env 0 m)) (K.add (K.mul (ofN K c') (evalMono K env 0 m')) (evalNP K env q))
    rw [ofN_mul K c c', evalMono_mul K env 0 m m', evalNP_mulT env c m q]
    lib_ring

/-- **the product of polynomials evaluates to the product.** -/
theorem evalNP_mul (env : Nat → R) : ∀ p q : List (Nat × List Nat),
    evalNP K env (mulNP p q) = K.mul (evalNP K env p) (evalNP K env q)
  | [], q => by
    show K.zero = K.mul K.zero (evalNP K env q)
    lib_ring
  | (c, m) :: p, q => by
    show evalNP K env (mulT c m q ++ mulNP p q)
      = K.mul (K.add (K.mul (ofN K c) (evalMono K env 0 m)) (evalNP K env p)) (evalNP K env q)
    rw [evalNP_append K env, evalNP_mulT K env c m q, evalNP_mul env p q]
    lib_ring

end

end PolyRefl1

#print axioms PolyRefl1.monoMul
#print axioms PolyRefl1.mulT
#print axioms PolyRefl1.mulNP
#print axioms PolyRefl1.ofN
#print axioms PolyRefl1.ofN_add
#print axioms PolyRefl1.ofN_mul
#print axioms PolyRefl1.pw
#print axioms PolyRefl1.pw_add
#print axioms PolyRefl1.evalMono
#print axioms PolyRefl1.evalMono_mul
#print axioms PolyRefl1.evalNP
#print axioms PolyRefl1.evalNP_append
#print axioms PolyRefl1.evalNP_mulT
#print axioms PolyRefl1.evalNP_mul
