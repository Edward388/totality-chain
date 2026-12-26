/-
  lang/PolyRefl3 — reflective polynomial identities, part 3 (expressions with subtraction). Expressions PE (variables,
  natural constants, +, ·, −) are sent to a pair (P, N) of polynomials with natural coefficients, value P − N (toNP):
      evalE e = evalNP P − evalNP N                                                          (evalE_toNP)
  and an identity between two expressions follows from equal normal forms of P_1 + N_2 and P_2 + N_1:
      norm (P_1 ++ N_2) = norm (P_2 ++ N_1)  ⇒  evalE e_1 = evalE e_2                          (refl_eq)
  The hypothesis is concrete data, checked by rfl; this is route (c) for the 16,837-term associativity identity of the
  chord law (LANGLANDS_LOG 2026-12-23).
    PE, evalE, monoVar, zadd, sadd, evalMono_var, toNP, evalE_toNP, refl_eq
  Lean 4 core plus lang/PolyRefl2; proofs by hand, no axioms.
-/
import lang.PolyRefl2

namespace PolyRefl3

open DetChain LibRing PolyRefl1 PolyRefl2

/-- polynomial expressions. -/
inductive PE where
  | var : Nat → PE
  | cst : Nat → PE
  | add : PE → PE → PE
  | mul : PE → PE → PE
  | neg : PE → PE

/-- the monomial of variable i. -/
def monoVar : Nat → List Nat
  | 0 => [1]
  | i + 1 => 0 :: monoVar i

theorem zadd : ∀ j : Nat, 0 + j = j
  | 0 => rfl
  | j + 1 => congrArg Nat.succ (zadd j)

theorem sadd (i : Nat) : ∀ j, (i + 1) + j = (i + j) + 1
  | 0 => rfl
  | j + 1 => congrArg Nat.succ (sadd i j)

/-- positive and negative parts. -/
def toNP : PE → List (Nat × List Nat) × List (Nat × List Nat)
  | PE.var i => ([(1, monoVar i)], [])
  | PE.cst n => ([(n, [])], [])
  | PE.add a b => ((toNP a).1 ++ (toNP b).1, (toNP a).2 ++ (toNP b).2)
  | PE.mul a b => (mulNP (toNP a).1 (toNP b).1 ++ mulNP (toNP a).2 (toNP b).2,
      mulNP (toNP a).1 (toNP b).2 ++ mulNP (toNP a).2 (toNP b).1)
  | PE.neg a => ((toNP a).2, (toNP a).1)

section
variable {R : Type} (K : CRing R)

def evalE (env : Nat → R) : PE → R
  | PE.var i => env i
  | PE.cst n => ofN K n
  | PE.add a b => K.add (evalE env a) (evalE env b)
  | PE.mul a b => K.mul (evalE env a) (evalE env b)
  | PE.neg a => K.neg (evalE env a)

theorem evalMono_var (env : Nat → R) : ∀ (i j : Nat), evalMono K env j (monoVar i) = env (i + j)
  | 0, j => by
    show K.mul (K.mul K.one (env j)) K.one = env (0 + j)
    rw [zadd j]
    lib_ring
  | i + 1, j => by
    show K.mul K.one (evalMono K env (j + 1) (monoVar i)) = env ((i + 1) + j)
    rw [evalMono_var env i (j + 1), sadd i j]
    show K.mul K.one (env (i + j + 1)) = env (i + j + 1)
    lib_ring

theorem evalE_toNP (env : Nat → R) : ∀ e : PE,
    evalE K env e = K.add (evalNP K env (toNP e).1) (K.neg (evalNP K env (toNP e).2))
  | PE.var i => by
    show env i = K.add (K.add (K.mul (K.add K.zero K.one) (evalMono K env 0 (monoVar i))) K.zero) (K.neg K.zero)
    rw [evalMono_var K env i 0]
    show env i = K.add (K.add (K.mul (K.add K.zero K.one) (env i)) K.zero) (K.neg K.zero)
    lib_ring
  | PE.cst n => by
    show ofN K n = K.add (K.add (K.mul (ofN K n) K.one) K.zero) (K.neg K.zero)
    lib_ring
  | PE.add a b => by
    show K.add (evalE K env a) (evalE K env b)
      = K.add (evalNP K env ((toNP a).1 ++ (toNP b).1)) (K.neg (evalNP K env ((toNP a).2 ++ (toNP b).2)))
    rw [evalE_toNP env a, evalE_toNP env b, evalNP_append K env, evalNP_append K env]
    lib_ring
  | PE.mul a b => by
    show K.mul (evalE K env a) (evalE K env b)
      = K.add (evalNP K env (mulNP (toNP a).1 (toNP b).1 ++ mulNP (toNP a).2 (toNP b).2))
          (K.neg (evalNP K env (mulNP (toNP a).1 (toNP b).2 ++ mulNP (toNP a).2 (toNP b).1)))
    rw [evalE_toNP env a, evalE_toNP env b, evalNP_append K env, evalNP_append K env,
      evalNP_mul K env, evalNP_mul K env, evalNP_mul K env, evalNP_mul K env]
    lib_ring
  | PE.neg a => by
    show K.neg (evalE K env a) = K.add (evalNP K env (toNP a).2) (K.neg (evalNP K env (toNP a).1))
    rw [evalE_toNP env a]
    lib_ring

/-- **an identity from equal normal forms.** -/
theorem refl_eq (env : Nat → R) (e1 e2 : PE)
    (h : norm ((toNP e1).1 ++ (toNP e2).2) = norm ((toNP e2).1 ++ (toNP e1).2)) :
    evalE K env e1 = evalE K env e2 := by
  have hh := eq_of_norm K env _ _ h
  rw [evalNP_append K env, evalNP_append K env] at hh
  rw [evalE_toNP K env e1, evalE_toNP K env e2]
  have e : K.add (evalNP K env (toNP e1).1) (K.neg (evalNP K env (toNP e1).2))
      = K.add (K.add (K.add (evalNP K env (toNP e1).1) (evalNP K env (toNP e2).2)) (K.neg (evalNP K env (toNP e1).2)))
          (K.neg (evalNP K env (toNP e2).2)) := by lib_ring
  rw [e, hh]
  lib_ring

end

end PolyRefl3

#print axioms PolyRefl3.PE
#print axioms PolyRefl3.monoVar
#print axioms PolyRefl3.zadd
#print axioms PolyRefl3.sadd
#print axioms PolyRefl3.toNP
#print axioms PolyRefl3.evalE
#print axioms PolyRefl3.evalMono_var
#print axioms PolyRefl3.evalE_toNP
#print axioms PolyRefl3.refl_eq
