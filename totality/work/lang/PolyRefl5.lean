/-
  lang/PolyRefl5 — reflective polynomial identities, part 5 (Boolean comparison). Instead of asking the elaborator to
  unify a normal form with a literal (lang/PolyRefl4.refl_lit, whose recursion depth grows with the length), the two
  normal forms are compared by a Boolean function evaluated by rfl:
      tbeq (norm (P_1 ++ N_2)) (norm (P_2 ++ N_1)) = true  ⇒  evalL e_1 = evalL e_2                  (refl_bool)
  with tbeq_eq (tbeq p q = true ⇒ p = q).
    tbeq, tbeq_eq, refl_bool
  Lean 4 core plus lang/PolyRefl4; proofs by hand, no axioms.
-/
import lang.PolyRefl4

namespace PolyRefl5

open DetChain LibRing PolyRefl1 PolyRefl2 PolyRefl3 PolyRefl4

/-- Boolean equality of term lists. -/
def tbeq : List (Nat × List Nat) → List (Nat × List Nat) → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | (c, m) :: p, (c', m') :: q => and (and (nbeq c c') (mbeq m m')) (tbeq p q)

theorem tbeq_eq : ∀ p q : List (Nat × List Nat), tbeq p q = true → p = q
  | [], [], _ => rfl
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h
  | (c, m) :: p, (c', m') :: q, h => by
    have h' : and (and (nbeq c c') (mbeq m m')) (tbeq p q) = true := h
    cases h1 : nbeq c c' with
    | false =>
      rw [h1] at h'
      exact Bool.noConfusion h'
    | true =>
      cases h2 : mbeq m m' with
      | false =>
        rw [h1, h2] at h'
        exact Bool.noConfusion h'
      | true =>
        cases h3 : tbeq p q with
        | false =>
          rw [h1, h2, h3] at h'
          exact Bool.noConfusion h'
        | true =>
          rw [nbeq_eq c c' h1, mbeq_eq m m' h2, tbeq_eq p q h3]

section
variable {R : Type} (K : CRing R)

/-- **an identity from a Boolean comparison of normal forms.** -/
theorem refl_bool (env : Nat → R) (e1 e2 : PL)
    (h : tbeq (norm ((toNPL e1).1 ++ (toNPL e2).2)) (norm ((toNPL e2).1 ++ (toNPL e1).2)) = true) :
    evalL K env e1 = evalL K env e2 := by
  have hh := eq_of_norm K env _ _ (tbeq_eq _ _ h)
  rw [evalNP_append K env, evalNP_append K env] at hh
  rw [evalL_toNPL K env e1, evalL_toNPL K env e2]
  have e : K.add (evalNP K env (toNPL e1).1) (K.neg (evalNP K env (toNPL e1).2))
      = K.add (K.add (K.add (evalNP K env (toNPL e1).1) (evalNP K env (toNPL e2).2)) (K.neg (evalNP K env (toNPL e1).2)))
          (K.neg (evalNP K env (toNPL e2).2)) := by lib_ring
  rw [e, hh]
  lib_ring

end

end PolyRefl5

#print axioms PolyRefl5.tbeq
#print axioms PolyRefl5.tbeq_eq
#print axioms PolyRefl5.refl_bool
