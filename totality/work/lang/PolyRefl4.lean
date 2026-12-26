/-
  lang/PolyRefl4 — reflective polynomial identities, part 4 (literal leaves, literal targets). Expressions PL are those
  of lang/PolyRefl3 with one more leaf, a literal polynomial (lit p, value evalNP p), so that large known polynomials
  enter as data instead of expression trees, and the identity check compares each side with a normal form C computed
  outside and written as a literal:
      norm (P_1 ++ N_2) = C  and  norm (P_2 ++ N_1) = C  ⇒  evalL e_1 = evalL e_2                   (refl_lit)
  Measured (2026-12-23): comparing norm A with norm B directly by rfl does not finish for 120 terms in 23 minutes,
  while each side against a literal finishes for 715 terms (10^4 raw terms) in under 4 minutes (data/assoc).
    PL, evalL, toNPL, evalL_toNPL, refl_lit
  Lean 4 core plus lang/PolyRefl3; proofs by hand, no axioms.
-/
import lang.PolyRefl3

namespace PolyRefl4

open DetChain LibRing PolyRefl1 PolyRefl2 PolyRefl3

/-- polynomial expressions with literal leaves. -/
inductive PL where
  | var : Nat → PL
  | cst : Nat → PL
  | lit : List (Nat × List Nat) → PL
  | add : PL → PL → PL
  | mul : PL → PL → PL
  | neg : PL → PL

/-- positive and negative parts. -/
def toNPL : PL → List (Nat × List Nat) × List (Nat × List Nat)
  | PL.var i => ([(1, monoVar i)], [])
  | PL.cst n => ([(n, [])], [])
  | PL.lit p => (p, [])
  | PL.add a b => ((toNPL a).1 ++ (toNPL b).1, (toNPL a).2 ++ (toNPL b).2)
  | PL.mul a b => (mulNP (toNPL a).1 (toNPL b).1 ++ mulNP (toNPL a).2 (toNPL b).2,
      mulNP (toNPL a).1 (toNPL b).2 ++ mulNP (toNPL a).2 (toNPL b).1)
  | PL.neg a => ((toNPL a).2, (toNPL a).1)

section
variable {R : Type} (K : CRing R)

def evalL (env : Nat → R) : PL → R
  | PL.var i => env i
  | PL.cst n => ofN K n
  | PL.lit p => evalNP K env p
  | PL.add a b => K.add (evalL env a) (evalL env b)
  | PL.mul a b => K.mul (evalL env a) (evalL env b)
  | PL.neg a => K.neg (evalL env a)

theorem evalL_toNPL (env : Nat → R) : ∀ e : PL,
    evalL K env e = K.add (evalNP K env (toNPL e).1) (K.neg (evalNP K env (toNPL e).2))
  | PL.var i => by
    show env i = K.add (K.add (K.mul (K.add K.zero K.one) (evalMono K env 0 (monoVar i))) K.zero) (K.neg K.zero)
    rw [evalMono_var K env i 0]
    show env i = K.add (K.add (K.mul (K.add K.zero K.one) (env i)) K.zero) (K.neg K.zero)
    lib_ring
  | PL.cst n => by
    show ofN K n = K.add (K.add (K.mul (ofN K n) K.one) K.zero) (K.neg K.zero)
    lib_ring
  | PL.lit p => by
    show evalNP K env p = K.add (evalNP K env p) (K.neg K.zero)
    lib_ring
  | PL.add a b => by
    show K.add (evalL K env a) (evalL K env b)
      = K.add (evalNP K env ((toNPL a).1 ++ (toNPL b).1)) (K.neg (evalNP K env ((toNPL a).2 ++ (toNPL b).2)))
    rw [evalL_toNPL env a, evalL_toNPL env b, evalNP_append K env, evalNP_append K env]
    lib_ring
  | PL.mul a b => by
    show K.mul (evalL K env a) (evalL K env b)
      = K.add (evalNP K env (mulNP (toNPL a).1 (toNPL b).1 ++ mulNP (toNPL a).2 (toNPL b).2))
          (K.neg (evalNP K env (mulNP (toNPL a).1 (toNPL b).2 ++ mulNP (toNPL a).2 (toNPL b).1)))
    rw [evalL_toNPL env a, evalL_toNPL env b, evalNP_append K env, evalNP_append K env,
      evalNP_mul K env, evalNP_mul K env, evalNP_mul K env, evalNP_mul K env]
    lib_ring
  | PL.neg a => by
    show K.neg (evalL K env a) = K.add (evalNP K env (toNPL a).2) (K.neg (evalNP K env (toNPL a).1))
    rw [evalL_toNPL env a]
    lib_ring

/-- **an identity from both sides normalizing to the same literal.** -/
theorem refl_lit (env : Nat → R) (e1 e2 : PL) (C : List (Nat × List Nat))
    (h1 : norm ((toNPL e1).1 ++ (toNPL e2).2) = C) (h2 : norm ((toNPL e2).1 ++ (toNPL e1).2) = C) :
    evalL K env e1 = evalL K env e2 := by
  have hh := eq_of_norm K env _ _ (Eq.trans h1 (Eq.symm h2))
  rw [evalNP_append K env, evalNP_append K env] at hh
  rw [evalL_toNPL K env e1, evalL_toNPL K env e2]
  have e : K.add (evalNP K env (toNPL e1).1) (K.neg (evalNP K env (toNPL e1).2))
      = K.add (K.add (K.add (evalNP K env (toNPL e1).1) (evalNP K env (toNPL e2).2)) (K.neg (evalNP K env (toNPL e1).2)))
          (K.neg (evalNP K env (toNPL e2).2)) := by lib_ring
  rw [e, hh]
  lib_ring

end

end PolyRefl4

#print axioms PolyRefl4.PL
#print axioms PolyRefl4.toNPL
#print axioms PolyRefl4.evalL
#print axioms PolyRefl4.evalL_toNPL
#print axioms PolyRefl4.refl_lit
