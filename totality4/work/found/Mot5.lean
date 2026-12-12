/-
  T333 piece Mot5. found/Mot5 -- homogeneity from the terms (definition ladder toward the standard
  conjectures and motives).

  natEqL l m = true exactly when l = m. If every term of a polynomial has an exponent vector of
  total degree d, the polynomial is homogeneous of degree d: a nonzero coefficient at e needs a
  term whose exponent vector equals e. This is the tool for the homogeneity of the generators of
  product varieties and of the diagonal (Mot6).
    * natEqL_eq, AllD, coeff_zero_of_none, homog_of_terms.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Mot4
import found.Pnp2

namespace Found.Mot5

open DetChain (CRing)
open Found.Mot1 (Mon Pol coeff natEqL tdeg Homog)

theorem natEqL_eq : forall l m : List Nat, natEqL l m = true -> l = m
  | [], [], _ => rfl
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h
  | a :: l, b :: m, h => by
    cases ha : Nat.beq a b with
    | false =>
      have h' : (Nat.beq a b && natEqL l m) = true := h
      rw [ha] at h'
      exact Bool.noConfusion h'
    | true =>
      have h' : (Nat.beq a b && natEqL l m) = true := h
      rw [ha] at h'
      rw [Found.Pnp2.beq_eq a b ha, natEqL_eq l m h']

section
variable {R : Type} (K : CRing R)

/-- Every term of p has an exponent vector of total degree d. -/
def AllD (d : Nat) : Pol R -> Prop
  | [] => True
  | t :: p => tdeg t.2 = d /\ AllD d p

/-- No term matches e: the coefficient is zero. -/
theorem coeff_zero_of_none (e : Mon) : forall p : Pol R, (forall t, t ∈ p -> natEqL t.2 e = false) ->
    coeff K e p = K.zero
  | [], _ => rfl
  | t :: p, h => by
    show K.add (Found.Mot1.coeff.selC (natEqL t.2 e) t.1 K.zero) (coeff K e p) = K.zero
    rw [h t (List.Mem.head p), coeff_zero_of_none e p (fun s hs => h s (List.Mem.tail t hs))]
    exact K.zero_add K.zero

theorem homog_of_terms (d : Nat) : forall p : Pol R, AllD d p -> Homog K d p
  | [], _ => fun _ he => absurd rfl he
  | t :: p, h => fun e he => by
    cases ht : natEqL t.2 e with
    | true => rw [<- natEqL_eq t.2 e ht]; exact h.1
    | false =>
      apply homog_of_terms d p h.2 e
      intro hp
      apply he
      show K.add (Found.Mot1.coeff.selC (natEqL t.2 e) t.1 K.zero) (coeff K e p) = K.zero
      rw [ht, hp]
      exact K.zero_add K.zero

end

end Found.Mot5

#print axioms Found.Mot5.natEqL_eq
#print axioms Found.Mot5.coeff_zero_of_none
#print axioms Found.Mot5.homog_of_terms
